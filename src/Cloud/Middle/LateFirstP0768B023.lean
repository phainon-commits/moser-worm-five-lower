import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3581830958101978,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346195509989891795),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3581830958101978,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨12244144504884992,[5, 4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4751711344801536,[12, 4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30047943988720384,[6, 2, 7, 1, 5, 12, 4, 9]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4881930390027264,[6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20131863809493760,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3581830958101978,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-9149062643003164,-8879972565267777),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3581830958101978,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨12244144504884992,[5, 4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4751711344801536,[12, 4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30047943988720384,[6, 2, 7, 1, 5, 12, 4, 9]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4881930390027264,[6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20131863809493760,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3581830958101978,-2152720621883098)]

def boxR00RRL : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-8879972565267777,-8745427526400083),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3581830958101978,-2152720621883098)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨12244144504884992,[5, 4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4751711344801536,[12, 4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30047943988720384,[6, 2, 7, 1, 5, 12, 4, 9]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4881930390027264,[6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20131863809493760,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3581830958101978,-2152720621883098)]

def boxR00RRRL : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3581830958101978,-2152720621883098)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨30073531670568192,[0, 6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨41984062367359744,[0, 6, 2, 7, 10, 1, 12, 4]⟩,.terminal⟩] .done

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(73100456770960552,75458536021636699),(346195509989891795,346637649849393573),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3581830958101978,-2152720621883098)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 0 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (768,27466,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346195509989891795),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨12244144504884992,[5, 4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4751711344801536,[12, 4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30047943988720384,[6, 2, 7, 1, 5, 12, 4, 9]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4881930390027264,[6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20131863809493760,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-9149062643003164,-8879972565267777),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨12244144504884992,[5, 4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4751711344801536,[12, 4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30047943988720384,[6, 2, 7, 1, 5, 12, 4, 9]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4881930390027264,[6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20131863809493760,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def boxR01RRL : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8879972565267777,-8745427526400083),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨12244144504884992,[5, 4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4751711344801536,[12, 4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30047943988720384,[6, 2, 7, 1, 5, 12, 4, 9]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4881930390027264,[6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20131863809493760,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def boxR01RRRL : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def boxR01RRRLL : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-18697915454427540),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def ruleR01RRRLL : FullHigh.Rule := .corner [⟨⟨12244144504884992,[5, 4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4751711344801536,[12, 4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30047943988720384,[6, 2, 7, 1, 5, 12, 4, 9]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4881930390027264,[6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20131863809493760,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLL : EfficientHigh.check ruleR01RRRLL boxR01RRRLL = true := by decide +kernel

theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLL boxR01RRRLL).symm.trans geometryR01RRRLL) hit

def boxR01RRRLR : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-18697915454427540,-18357953355256130),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def boxR01RRRLRL : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-18697915454427540,-18527934404841835),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def ruleR01RRRLRL : FullHigh.Rule := .corner [⟨⟨12244144504884992,[5, 4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4751711344801536,[12, 4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30047943988720384,[6, 2, 7, 1, 5, 12, 4, 9]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4881930390027264,[6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20131863809493760,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLRL : EfficientHigh.check ruleR01RRRLRL boxR01RRRLRL = true := by decide +kernel

theorem areaR01RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRL boxR01RRRLRL).symm.trans geometryR01RRRLRL) hit

def boxR01RRRLRR : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-18527934404841835,-18357953355256130),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def boxR01RRRLRRL : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(3537118876014220,5305678314021330),(-18527934404841835,-18357953355256130),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def ruleR01RRRLRRL : FullHigh.Rule := .corner [⟨⟨12244144504884992,[5, 4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4751711344801536,[12, 4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30047943988720384,[6, 2, 7, 1, 5, 12, 4, 9]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4881930390027264,[6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20131863809493760,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLRRL : EfficientHigh.check ruleR01RRRLRRL boxR01RRRLRRL = true := by decide +kernel

theorem areaR01RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRRL boxR01RRRLRRL).symm.trans geometryR01RRRLRRL) hit

def boxR01RRRLRRR : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(-18527934404841835,-18357953355256130),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def boxR01RRRLRRRL : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(-18527934404841835,-18357953355256130),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-3160361046542555)]

def ruleR01RRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRLRRRL : EfficientHigh.check ruleR01RRRLRRRL boxR01RRRLRRRL = true := by decide +kernel

theorem areaR01RRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRRRL boxR01RRRLRRRL).symm.trans geometryR01RRRLRRRL) hit

def boxR01RRRLRRRR : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(-18527934404841835,-18357953355256130),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3160361046542555,-2152720621883098)]

def ruleR01RRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRLRRRR : EfficientHigh.check ruleR01RRRLRRRR boxR01RRRLRRRR = true := by decide +kernel

theorem areaR01RRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRRRR boxR01RRRLRRRR).symm.trans geometryR01RRRLRRRR) hit

theorem areaR01RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLRRR 8 hit with left | right
  · exact areaR01RRRLRRRL p w left
  · exact areaR01RRRLRRRR p w right

theorem areaR01RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLRR 2 hit with left | right
  · exact areaR01RRRLRRL p w left
  · exact areaR01RRRLRRR p w right

theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLR 3 hit with left | right
  · exact areaR01RRRLRL p w left
  · exact areaR01RRRLRR p w right

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 3 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right

def boxR01RRRR : Box := [(73100456770960552,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8745427526400083,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4168001471202012,-2152720621883098)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨12244144504884992,[5, 4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4751711344801536,[12, 4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30047943988720384,[6, 2, 7, 1, 5, 12, 4, 9]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4881930390027264,[6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20131863809493760,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := by decide +kernel

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 0 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (768,27466,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8715000666885611),(-1359848396685640,0),(-3409603940864105,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346195509989891795),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8715000666885611),(-1359848396685640,0),(-3409603940864105,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨12244144504884992,[5, 4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4751711344801536,[12, 4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30047943988720384,[6, 2, 7, 1, 5, 12, 4, 9]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4881930390027264,[6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20131863809493760,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-9687242798473938,-8715000666885611),(-1359848396685640,0),(-3409603940864105,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done))) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (768,27466,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(344869090411386463,345311230270888240),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8879972565267777),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8879972565267777,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRLL : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRLLL : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRLLLL : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8879972565267777,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRLLLLL : Box := [(66026219018932111,67205258644270184),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8879972565267777,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03RRLLLLL : EfficientHigh.check ruleR03RRLLLLL boxR03RRLLLLL = true := by decide +kernel

theorem areaR03RRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLLLL boxR03RRLLLLL).symm.trans geometryR03RRLLLLL) hit

def boxR03RRLLLLR : Box := [(67205258644270184,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8879972565267777,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRLLLLR : FullHigh.Rule := .corner [⟨⟨22741848467200768,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨48066191935106816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1249553635620352,[7, 1, 4, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR03RRLLLLR : EfficientHigh.check ruleR03RRLLLLR boxR03RRLLLLR = true := by decide +kernel

theorem areaR03RRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLLLR boxR03RRLLLLR).symm.trans geometryR03RRLLLLR) hit

theorem areaR03RRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLLLL 0 hit with left | right
  · exact areaR03RRLLLLL p w left
  · exact areaR03RRLLLLR p w right

def boxR03RRLLLR : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-8879972565267777,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRLLLR : FullHigh.Rule := .corner [⟨⟨22741848467200768,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨48066191935106816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1249553635620352,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03RRLLLR : EfficientHigh.check ruleR03RRLLLR boxR03RRLLLR = true := by decide +kernel

theorem areaR03RRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLLR boxR03RRLLLR).symm.trans geometryR03RRLLLR) hit

theorem areaR03RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLLL 3 hit with left | right
  · exact areaR03RRLLLL p w left
  · exact areaR03RRLLLR p w right

def boxR03RRLLR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR03RRLLR : EfficientHigh.check ruleR03RRLLR boxR03RRLLR = true := by decide +kernel

theorem areaR03RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLR boxR03RRLLR).symm.trans geometryR03RRLLR) hit

theorem areaR03RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLL 0 hit with left | right
  · exact areaR03RRLLL p w left
  · exact areaR03RRLLR p w right

def boxR03RRLR : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRLRL : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRLRLL : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRLRLLL : Box := [(66026219018932111,67205258644270184),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,3) .done .done) .done)))

theorem geometryR03RRLRLLL : EfficientHigh.check ruleR03RRLRLLL boxR03RRLRLLL = true := by decide +kernel

theorem areaR03RRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRLLL boxR03RRLRLLL).symm.trans geometryR03RRLRLLL) hit

def boxR03RRLRLLR : Box := [(67205258644270184,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRLRLLR : FullHigh.Rule := .corner [⟨⟨19788420043736832,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨47271008163493120,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4998165830697984,[4, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03RRLRLLR : EfficientHigh.check ruleR03RRLRLLR boxR03RRLRLLR = true := by decide +kernel

theorem areaR03RRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRLLR boxR03RRLRLLR).symm.trans geometryR03RRLRLLR) hit

theorem areaR03RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLRLL 0 hit with left | right
  · exact areaR03RRLRLLL p w left
  · exact areaR03RRLRLLR p w right

def boxR03RRLRLR : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRLRLR : FullHigh.Rule := .corner [⟨⟨21159765461960448,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨47530460049444352,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3367368526523136,[4, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03RRLRLR : EfficientHigh.check ruleR03RRLRLR boxR03RRLRLR = true := by decide +kernel

theorem areaR03RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRLR boxR03RRLRLR).symm.trans geometryR03RRLRLR) hit

theorem areaR03RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLRL 3 hit with left | right
  · exact areaR03RRLRLL p w left
  · exact areaR03RRLRLR p w right

def boxR03RRLRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR03RRLRR : EfficientHigh.check ruleR03RRLRR boxR03RRLRR = true := by decide +kernel

theorem areaR03RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRR boxR03RRLRR).symm.trans geometryR03RRLRR) hit

theorem areaR03RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLR 0 hit with left | right
  · exact areaR03RRLRL p w left
  · exact areaR03RRLRR p w right

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRL 5 hit with left | right
  · exact areaR03RRLL p w left
  · exact areaR03RRLR p w right

def boxR03RRR : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRRL : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRRLL : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRRLL : FullHigh.Rule := .corner [⟨⟨22741848467200768,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨48066191935106816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1249553635620352,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03RRRLL : EfficientHigh.check ruleR03RRRLL boxR03RRRLL = true := by decide +kernel

theorem areaR03RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLL boxR03RRRLL).symm.trans geometryR03RRRLL) hit

def boxR03RRRLR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR03RRRLR : EfficientHigh.check ruleR03RRRLR boxR03RRRLR = true := by decide +kernel

theorem areaR03RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLR boxR03RRRLR).symm.trans geometryR03RRRLR) hit

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRL 0 hit with left | right
  · exact areaR03RRRLL p w left
  · exact areaR03RRRLR p w right

def boxR03RRRR : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRRRL : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRRRLL : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRRRLL : FullHigh.Rule := .corner [⟨⟨22741848467200768,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨48066191935106816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1249553635620352,[7, 1, 4, 0, 9, 6, 2]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done))))

theorem geometryR03RRRRLL : EfficientHigh.check ruleR03RRRRLL boxR03RRRRLL = true := by decide +kernel

theorem areaR03RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLL boxR03RRRRLL).symm.trans geometryR03RRRRLL) hit

def boxR03RRRRLR : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRRRLRL : Box := [(66026219018932111,67205258644270184),(345311230270888240,345753370130390018),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03RRRRLRL : EfficientHigh.check ruleR03RRRRLRL boxR03RRRRLRL = true := by decide +kernel

theorem areaR03RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLRL boxR03RRRRLRL).symm.trans geometryR03RRRRLRL) hit

def boxR03RRRRLRR : Box := [(67205258644270184,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRRRLRRL : Box := [(67205258644270184,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR03RRRRLRRLL : Box := [(67205258644270184,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8879972565267777,-8745427526400083),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR03RRRRLRRLL : FullHigh.Rule := .corner [⟨⟨70325886456924928,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1731707581003008,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03RRRRLRRLL : EfficientHigh.check ruleR03RRRRLRRLL boxR03RRRRLRRLL = true := by decide +kernel

theorem areaR03RRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLRRLL boxR03RRRRLRRLL).symm.trans geometryR03RRRRLRRLL) hit

def boxR03RRRRLRRLR : Box := [(67205258644270184,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8745427526400083,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR03RRRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) .done .done)))

theorem geometryR03RRRRLRRLR : EfficientHigh.check ruleR03RRRRLRRLR boxR03RRRRLRRLR = true := by decide +kernel

theorem areaR03RRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLRRLR boxR03RRRRLRRLR).symm.trans geometryR03RRRRLRRLR) hit

theorem areaR03RRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLRRL 4 hit with left | right
  · exact areaR03RRRRLRRLL p w left
  · exact areaR03RRRRLRRLR p w right

def boxR03RRRRLRRR : Box := [(67205258644270184,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRRRLRRRL : Box := [(67205258644270184,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8879972565267777,-8745427526400083),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRRRLRRRL : FullHigh.Rule := .corner [⟨⟨1731707581003008,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨70325886456924928,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03RRRRLRRRL : EfficientHigh.check ruleR03RRRRLRRRL boxR03RRRRLRRRL = true := by decide +kernel

theorem areaR03RRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLRRRL boxR03RRRRLRRRL).symm.trans geometryR03RRRRLRRRL) hit

def boxR03RRRRLRRRR : Box := [(67205258644270184,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8745427526400083,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRRRLRRRRL : Box := [(67205258644270184,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-8745427526400083,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRRRLRRRRL : FullHigh.Rule := .corner [⟨⟨23991402102820608,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨48066191935107328,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) .done .done)))

theorem geometryR03RRRRLRRRRL : EfficientHigh.check ruleR03RRRRLRRRRL boxR03RRRRLRRRRL = true := by decide +kernel

theorem areaR03RRRRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLRRRRL boxR03RRRRLRRRRL).symm.trans geometryR03RRRRLRRRRL) hit

def boxR03RRRRLRRRRR : Box := [(67205258644270184,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-13938446066027803,-13598483966856393),(-8745427526400083,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRRRLRRRRRL : Box := [(67205258644270184,67794778456939221),(345311230270888240,345753370130390018),(0,3537118876014220),(-13938446066027803,-13598483966856393),(-8745427526400083,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRRRLRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03RRRRLRRRRRL : EfficientHigh.check ruleR03RRRRLRRRRRL boxR03RRRRLRRRRRL = true := by decide +kernel

theorem areaR03RRRRLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLRRRRRL boxR03RRRRLRRRRRL).symm.trans geometryR03RRRRLRRRRRL) hit

def boxR03RRRRLRRRRRR : Box := [(67794778456939221,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-13938446066027803,-13598483966856393),(-8745427526400083,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRRRLRRRRRRL : Box := [(67794778456939221,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-13938446066027803,-13598483966856393),(-8745427526400083,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRRRLRRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03RRRRLRRRRRRL : EfficientHigh.check ruleR03RRRRLRRRRRRL boxR03RRRRLRRRRRRL = true := by decide +kernel

theorem areaR03RRRRLRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLRRRRRRL boxR03RRRRLRRRRRRL).symm.trans geometryR03RRRRLRRRRRRL) hit

def boxR03RRRRLRRRRRRR : Box := [(67794778456939221,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-13938446066027803,-13598483966856393),(-8745427526400083,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRRRLRRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03RRRRLRRRRRRR : EfficientHigh.check ruleR03RRRRLRRRRRRR boxR03RRRRLRRRRRRR = true := by decide +kernel

theorem areaR03RRRRLRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLRRRRRRR boxR03RRRRLRRRRRRR).symm.trans geometryR03RRRRLRRRRRRR) hit

theorem areaR03RRRRLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLRRRRRR 6 hit with left | right
  · exact areaR03RRRRLRRRRRRL p w left
  · exact areaR03RRRRLRRRRRRR p w right

theorem areaR03RRRRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLRRRRR 0 hit with left | right
  · exact areaR03RRRRLRRRRRL p w left
  · exact areaR03RRRRLRRRRRR p w right

theorem areaR03RRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLRRRR 3 hit with left | right
  · exact areaR03RRRRLRRRRL p w left
  · exact areaR03RRRRLRRRRR p w right

theorem areaR03RRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLRRR 4 hit with left | right
  · exact areaR03RRRRLRRRL p w left
  · exact areaR03RRRRLRRRR p w right

theorem areaR03RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLRR 7 hit with left | right
  · exact areaR03RRRRLRRL p w left
  · exact areaR03RRRRLRRR p w right

theorem areaR03RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLR 0 hit with left | right
  · exact areaR03RRRRLRL p w left
  · exact areaR03RRRRLRR p w right

theorem areaR03RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRL 3 hit with left | right
  · exact areaR03RRRRLL p w left
  · exact areaR03RRRRLR p w right

def boxR03RRRRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR03RRRRR : EfficientHigh.check ruleR03RRRRR boxR03RRRRR = true := by decide +kernel

theorem areaR03RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRR boxR03RRRRR).symm.trans geometryR03RRRRR) hit

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRR 0 hit with left | right
  · exact areaR03RRRRL p w left
  · exact areaR03RRRRR p w right

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 5 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (768,27488,17,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(344869090411386463,345311230270888240),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8879972565267777),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-8879972565267777,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLL : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLLL : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLL : EfficientHigh.check ruleR04RRLLL boxR04RRLLL = true := by decide +kernel

theorem areaR04RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLL boxR04RRLLL).symm.trans geometryR04RRLLL) hit

def boxR04RRLLR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLLRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLLRLL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLLRLLL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLLRLLL : EfficientHigh.check ruleR04RRLLRLLL boxR04RRLLRLLL = true := by decide +kernel

theorem areaR04RRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRLLL boxR04RRLLRLLL).symm.trans geometryR04RRLLRLLL) hit

def boxR04RRLLRLLR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLLRLLR : FullHigh.Rule := .corner [⟨⟨69791083823710720,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨2266510214217216,[2, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,1) .done .done))

theorem geometryR04RRLLRLLR : EfficientHigh.check ruleR04RRLLRLLR boxR04RRLLRLLR = true := by decide +kernel

theorem areaR04RRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRLLR boxR04RRLLRLLR).symm.trans geometryR04RRLLRLLR) hit

theorem areaR04RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRLL 7 hit with left | right
  · exact areaR04RRLLRLLL p w left
  · exact areaR04RRLLRLLR p w right

def boxR04RRLLRLR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLLRLRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLLRLRL : EfficientHigh.check ruleR04RRLLRLRL boxR04RRLLRLRL = true := by decide +kernel

theorem areaR04RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRLRL boxR04RRLLRLRL).symm.trans geometryR04RRLLRLRL) hit

def boxR04RRLLRLRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLLRLRR : FullHigh.Rule := .corner [⟨⟨430623261094912,[2, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨68262616399497728,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3364354377335296,[2, 1, 4, 0, 9, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))

theorem geometryR04RRLLRLRR : EfficientHigh.check ruleR04RRLLRLRR boxR04RRLLRLRR = true := by decide +kernel

theorem areaR04RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRLRR boxR04RRLLRLRR).symm.trans geometryR04RRLLRLRR) hit

theorem areaR04RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRLR 7 hit with left | right
  · exact areaR04RRLLRLRL p w left
  · exact areaR04RRLLRLRR p w right

theorem areaR04RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRL 3 hit with left | right
  · exact areaR04RRLLRLL p w left
  · exact areaR04RRLLRLR p w right

def boxR04RRLLRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR04RRLLRR : EfficientHigh.check ruleR04RRLLRR boxR04RRLLRR = true := by decide +kernel

theorem areaR04RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRR boxR04RRLLRR).symm.trans geometryR04RRLLRR) hit

theorem areaR04RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLR 3 hit with left | right
  · exact areaR04RRLLRL p w left
  · exact areaR04RRLLRR p w right

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLL 0 hit with left | right
  · exact areaR04RRLLL p w left
  · exact areaR04RRLLR p w right

def boxR04RRLR : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRL : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRL : FullHigh.Rule := .corner [⟨⟨57867083656457472,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4158323184162816,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨10032187197307648,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR04RRLRL : EfficientHigh.check ruleR04RRLRL boxR04RRLRL = true := by decide +kernel

theorem areaR04RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRL boxR04RRLRL).symm.trans geometryR04RRLRL) hit

def boxR04RRLRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLLL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLLL : FullHigh.Rule := .corner [⟨⟨70869826642432512,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨347270215457536,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨840497180037888,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLLL : EfficientHigh.check ruleR04RRLRRLLL boxR04RRLRRLLL = true := by decide +kernel

theorem areaR04RRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLLL boxR04RRLRRLLL).symm.trans geometryR04RRLRRLLL) hit

def boxR04RRLRRLLR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLLRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-8879972565267777,-8745427526400083),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLLRL : EfficientHigh.check ruleR04RRLRRLLRL boxR04RRLRRLLRL = true := by decide +kernel

theorem areaR04RRLRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLLRL boxR04RRLRRLLRL).symm.trans geometryR04RRLRRLLRL) hit

def boxR04RRLRRLLRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLLRRL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLLRRLL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-16148199710641967),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLLRRLLL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-16148199710641967),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLLRRLLL : EfficientHigh.check ruleR04RRLRRLLRRLLL boxR04RRLRRLLRRLLL = true := by decide +kernel

theorem areaR04RRLRRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLLRRLLL boxR04RRLRRLLRRLLL).symm.trans geometryR04RRLRRLLRRLLL) hit

def boxR04RRLRRLLRRLLR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-16148199710641967),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLLRRLLR : EfficientHigh.check ruleR04RRLRRLLRRLLR boxR04RRLRRLLRRLLR = true := by decide +kernel

theorem areaR04RRLRRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLLRRLLR boxR04RRLRRLLRRLLR).symm.trans geometryR04RRLRRLLRRLLR) hit

theorem areaR04RRLRRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLLRRLL 6 hit with left | right
  · exact areaR04RRLRRLLRRLLL p w left
  · exact areaR04RRLRRLLRRLLR p w right

def boxR04RRLRRLLRRLR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16148199710641967,-15978218661056262),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLLRRLRL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16148199710641967,-15978218661056262),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLLRRLRL : EfficientHigh.check ruleR04RRLRRLLRRLRL boxR04RRLRRLLRRLRL = true := by decide +kernel

theorem areaR04RRLRRLLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLLRRLRL boxR04RRLRRLLRRLRL).symm.trans geometryR04RRLRRLLRRLRL) hit

def boxR04RRLRRLLRRLRR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16148199710641967,-15978218661056262),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLLRRLRR : EfficientHigh.check ruleR04RRLRRLLRRLRR boxR04RRLRRLLRRLRR = true := by decide +kernel

theorem areaR04RRLRRLLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLLRRLRR boxR04RRLRRLLRRLRR).symm.trans geometryR04RRLRRLLRRLRR) hit

theorem areaR04RRLRRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLLRRLR 6 hit with left | right
  · exact areaR04RRLRRLLRRLRL p w left
  · exact areaR04RRLRRLLRRLRR p w right

theorem areaR04RRLRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLLRRL 3 hit with left | right
  · exact areaR04RRLRRLLRRLL p w left
  · exact areaR04RRLRRLLRRLR p w right

def boxR04RRLRRLLRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR04RRLRRLLRRR : EfficientHigh.check ruleR04RRLRRLLRRR boxR04RRLRRLLRRR = true := by decide +kernel

theorem areaR04RRLRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLLRRR boxR04RRLRRLLRRR).symm.trans geometryR04RRLRRLLRRR) hit

theorem areaR04RRLRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLLRR 0 hit with left | right
  · exact areaR04RRLRRLLRRL p w left
  · exact areaR04RRLRRLLRRR p w right

theorem areaR04RRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLLR 4 hit with left | right
  · exact areaR04RRLRRLLRL p w left
  · exact areaR04RRLRRLLRR p w right

theorem areaR04RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLL 7 hit with left | right
  · exact areaR04RRLRRLLL p w left
  · exact areaR04RRLRRLLR p w right

def boxR04RRLRRLR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRLL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8879972565267777,-8745427526400083),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLRLL : EfficientHigh.check ruleR04RRLRRLRLL boxR04RRLRRLRLL = true := by decide +kernel

theorem areaR04RRLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRLL boxR04RRLRRLRLL).symm.trans geometryR04RRLRRLRLL) hit

def boxR04RRLRRLRLR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRLRL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR04RRLRRLRLRL : EfficientHigh.check ruleR04RRLRRLRLRL boxR04RRLRRLRLRL = true := by decide +kernel

theorem areaR04RRLRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRLRL boxR04RRLRRLRLRL).symm.trans geometryR04RRLRRLRLRL) hit

def boxR04RRLRRLRLRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRLRRL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15808237611470557),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRLRRL : FullHigh.Rule := .corner [⟨⟨71164872910660352,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨261477202931968,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨631243924335616,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done))))

theorem geometryR04RRLRRLRLRRL : EfficientHigh.check ruleR04RRLRRLRLRRL boxR04RRLRRLRLRRL = true := by decide +kernel

theorem areaR04RRLRRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRLRRL boxR04RRLRRLRLRRL).symm.trans geometryR04RRLRRLRLRRL) hit

def boxR04RRLRRLRLRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15808237611470557,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRLRRRL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15808237611470557,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLRLRRRL : EfficientHigh.check ruleR04RRLRRLRLRRRL boxR04RRLRRLRLRRRL = true := by decide +kernel

theorem areaR04RRLRRLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRLRRRL boxR04RRLRRLRLRRRL).symm.trans geometryR04RRLRRLRLRRRL) hit

def boxR04RRLRRLRLRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15808237611470557,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLRLRRRR : EfficientHigh.check ruleR04RRLRRLRLRRRR boxR04RRLRRLRLRRRR = true := by decide +kernel

theorem areaR04RRLRRLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRLRRRR boxR04RRLRRLRLRRRR).symm.trans geometryR04RRLRRLRLRRRR) hit

theorem areaR04RRLRRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLRLRRR 6 hit with left | right
  · exact areaR04RRLRRLRLRRRL p w left
  · exact areaR04RRLRRLRLRRRR p w right

theorem areaR04RRLRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLRLRR 3 hit with left | right
  · exact areaR04RRLRRLRLRRL p w left
  · exact areaR04RRLRRLRLRRR p w right

theorem areaR04RRLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLRLR 0 hit with left | right
  · exact areaR04RRLRRLRLRL p w left
  · exact areaR04RRLRRLRLRR p w right

theorem areaR04RRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLRL 4 hit with left | right
  · exact areaR04RRLRRLRLL p w left
  · exact areaR04RRLRRLRLR p w right

def boxR04RRLRRLRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8879972565267777,-8745427526400083),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLRRL : EfficientHigh.check ruleR04RRLRRLRRL boxR04RRLRRLRRL = true := by decide +kernel

theorem areaR04RRLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRRL boxR04RRLRRLRRL).symm.trans geometryR04RRLRRLRRL) hit

def boxR04RRLRRLRRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRRRL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRRRLL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15808237611470557),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRRRLLL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15808237611470557),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLRRRLLL : EfficientHigh.check ruleR04RRLRRLRRRLLL boxR04RRLRRLRRRLLL = true := by decide +kernel

theorem areaR04RRLRRLRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRRRLLL boxR04RRLRRLRRRLLL).symm.trans geometryR04RRLRRLRRRLLL) hit

def boxR04RRLRRLRRRLLR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15808237611470557),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLRRRLLR : EfficientHigh.check ruleR04RRLRRLRRRLLR boxR04RRLRRLRRRLLR = true := by decide +kernel

theorem areaR04RRLRRLRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRRRLLR boxR04RRLRRLRRRLLR).symm.trans geometryR04RRLRRLRRRLLR) hit

theorem areaR04RRLRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLRRRLL 6 hit with left | right
  · exact areaR04RRLRRLRRRLLL p w left
  · exact areaR04RRLRRLRRRLLR p w right

def boxR04RRLRRLRRRLR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15808237611470557,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRRRLRL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15808237611470557,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLRRRLRL : EfficientHigh.check ruleR04RRLRRLRRRLRL boxR04RRLRRLRRRLRL = true := by decide +kernel

theorem areaR04RRLRRLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRRRLRL boxR04RRLRRLRRRLRL).symm.trans geometryR04RRLRRLRRRLRL) hit

def boxR04RRLRRLRRRLRR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15808237611470557,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLRRRLRR : EfficientHigh.check ruleR04RRLRRLRRRLRR boxR04RRLRRLRRRLRR = true := by decide +kernel

theorem areaR04RRLRRLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRRRLRR boxR04RRLRRLRRRLRR).symm.trans geometryR04RRLRRLRRRLRR) hit

theorem areaR04RRLRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLRRRLR 6 hit with left | right
  · exact areaR04RRLRRLRRRLRL p w left
  · exact areaR04RRLRRLRRRLRR p w right

theorem areaR04RRLRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLRRRL 3 hit with left | right
  · exact areaR04RRLRRLRRRLL p w left
  · exact areaR04RRLRRLRRRLR p w right

def boxR04RRLRRLRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRRRRL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15808237611470557),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRRRRLL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15808237611470557),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLRRRRLL : EfficientHigh.check ruleR04RRLRRLRRRRLL boxR04RRLRRLRRRRLL = true := by decide +kernel

theorem areaR04RRLRRLRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRRRRLL boxR04RRLRRLRRRRLL).symm.trans geometryR04RRLRRLRRRRLL) hit

def boxR04RRLRRLRRRRLR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15978218661056262,-15808237611470557),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLRRRRLR : EfficientHigh.check ruleR04RRLRRLRRRRLR boxR04RRLRRLRRRRLR = true := by decide +kernel

theorem areaR04RRLRRLRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRRRRLR boxR04RRLRRLRRRRLR).symm.trans geometryR04RRLRRLRRRRLR) hit

theorem areaR04RRLRRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLRRRRL 6 hit with left | right
  · exact areaR04RRLRRLRRRRLL p w left
  · exact areaR04RRLRRLRRRRLR p w right

def boxR04RRLRRLRRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15808237611470557,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRLRRRRRL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15808237611470557,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLRRRRRL : EfficientHigh.check ruleR04RRLRRLRRRRRL boxR04RRLRRLRRRRRL = true := by decide +kernel

theorem areaR04RRLRRLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRRRRRL boxR04RRLRRLRRRRRL).symm.trans geometryR04RRLRRLRRRRRL) hit

def boxR04RRLRRLRRRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15808237611470557,-15638256561884852),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRLRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRLRRRRRR : EfficientHigh.check ruleR04RRLRRLRRRRRR boxR04RRLRRLRRRRRR = true := by decide +kernel

theorem areaR04RRLRRLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRLRRRRRR boxR04RRLRRLRRRRRR).symm.trans geometryR04RRLRRLRRRRRR) hit

theorem areaR04RRLRRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLRRRRR 6 hit with left | right
  · exact areaR04RRLRRLRRRRRL p w left
  · exact areaR04RRLRRLRRRRRR p w right

theorem areaR04RRLRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLRRRR 3 hit with left | right
  · exact areaR04RRLRRLRRRRL p w left
  · exact areaR04RRLRRLRRRRR p w right

theorem areaR04RRLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLRRR 0 hit with left | right
  · exact areaR04RRLRRLRRRL p w left
  · exact areaR04RRLRRLRRRR p w right

theorem areaR04RRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLRR 4 hit with left | right
  · exact areaR04RRLRRLRRL p w left
  · exact areaR04RRLRRLRRR p w right

theorem areaR04RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRLR 7 hit with left | right
  · exact areaR04RRLRRLRL p w left
  · exact areaR04RRLRRLRR p w right

theorem areaR04RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRL 3 hit with left | right
  · exact areaR04RRLRRLL p w left
  · exact areaR04RRLRRLR p w right

def boxR04RRLRRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15298294462713442),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRLL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15298294462713442),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRLLL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15298294462713442),(-8879972565267777,-8745427526400083),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRLLL : EfficientHigh.check ruleR04RRLRRRLLL boxR04RRLRRRLLL = true := by decide +kernel

theorem areaR04RRLRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRLLL boxR04RRLRRRLLL).symm.trans geometryR04RRLRRRLLL) hit

def boxR04RRLRRRLLR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15298294462713442),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done (.branch (0,3) .done .done)))) .done) .done)

theorem geometryR04RRLRRRLLR : EfficientHigh.check ruleR04RRLRRRLLR boxR04RRLRRRLLR = true := by decide +kernel

theorem areaR04RRLRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRLLR boxR04RRLRRRLLR).symm.trans geometryR04RRLRRRLLR) hit

theorem areaR04RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRLL 4 hit with left | right
  · exact areaR04RRLRRRLLL p w left
  · exact areaR04RRLRRRLLR p w right

def boxR04RRLRRRLR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15298294462713442),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRLRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15298294462713442),(-8879972565267777,-8745427526400083),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRLRL : EfficientHigh.check ruleR04RRLRRRLRL boxR04RRLRRRLRL = true := by decide +kernel

theorem areaR04RRLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRLRL boxR04RRLRRRLRL).symm.trans geometryR04RRLRRRLRL) hit

def boxR04RRLRRRLRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15298294462713442),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRLRRL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15298294462713442),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRLRRLL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15468275512299147),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRLRRLLL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15468275512299147),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRLRRLLL : EfficientHigh.check ruleR04RRLRRRLRRLLL boxR04RRLRRRLRRLLL = true := by decide +kernel

theorem areaR04RRLRRRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRLRRLLL boxR04RRLRRRLRRLLL).symm.trans geometryR04RRLRRRLRRLLL) hit

def boxR04RRLRRRLRRLLR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15468275512299147),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRLRRLLR : EfficientHigh.check ruleR04RRLRRRLRRLLR boxR04RRLRRRLRRLLR = true := by decide +kernel

theorem areaR04RRLRRRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRLRRLLR boxR04RRLRRRLRRLLR).symm.trans geometryR04RRLRRRLRRLLR) hit

theorem areaR04RRLRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRLRRLL 6 hit with left | right
  · exact areaR04RRLRRRLRRLLL p w left
  · exact areaR04RRLRRRLRRLLR p w right

def boxR04RRLRRRLRRLR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15468275512299147,-15298294462713442),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRLRRLRL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15468275512299147,-15298294462713442),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRLRRLRL : EfficientHigh.check ruleR04RRLRRRLRRLRL boxR04RRLRRRLRRLRL = true := by decide +kernel

theorem areaR04RRLRRRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRLRRLRL boxR04RRLRRRLRRLRL).symm.trans geometryR04RRLRRRLRRLRL) hit

def boxR04RRLRRRLRRLRR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15468275512299147,-15298294462713442),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRLRRLRR : EfficientHigh.check ruleR04RRLRRRLRRLRR boxR04RRLRRRLRRLRR = true := by decide +kernel

theorem areaR04RRLRRRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRLRRLRR boxR04RRLRRRLRRLRR).symm.trans geometryR04RRLRRRLRRLRR) hit

theorem areaR04RRLRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRLRRLR 6 hit with left | right
  · exact areaR04RRLRRRLRRLRL p w left
  · exact areaR04RRLRRRLRRLRR p w right

theorem areaR04RRLRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRLRRL 3 hit with left | right
  · exact areaR04RRLRRRLRRLL p w left
  · exact areaR04RRLRRRLRRLR p w right

def boxR04RRLRRRLRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15298294462713442),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRLRRRL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15468275512299147),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRLRRRLL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15468275512299147),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRLRRRLL : EfficientHigh.check ruleR04RRLRRRLRRRLL boxR04RRLRRRLRRRLL = true := by decide +kernel

theorem areaR04RRLRRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRLRRRLL boxR04RRLRRRLRRRLL).symm.trans geometryR04RRLRRRLRRRLL) hit

def boxR04RRLRRRLRRRLR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-15468275512299147),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRLRRRLR : EfficientHigh.check ruleR04RRLRRRLRRRLR boxR04RRLRRRLRRRLR = true := by decide +kernel

theorem areaR04RRLRRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRLRRRLR boxR04RRLRRRLRRRLR).symm.trans geometryR04RRLRRRLRRRLR) hit

theorem areaR04RRLRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRLRRRL 6 hit with left | right
  · exact areaR04RRLRRRLRRRLL p w left
  · exact areaR04RRLRRRLRRRLR p w right

def boxR04RRLRRRLRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15468275512299147,-15298294462713442),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRLRRRRL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15468275512299147,-15298294462713442),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRLRRRRL : EfficientHigh.check ruleR04RRLRRRLRRRRL boxR04RRLRRRLRRRRL = true := by decide +kernel

theorem areaR04RRLRRRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRLRRRRL boxR04RRLRRRLRRRRL).symm.trans geometryR04RRLRRRLRRRRL) hit

def boxR04RRLRRRLRRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15468275512299147,-15298294462713442),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRLRRRRR : EfficientHigh.check ruleR04RRLRRRLRRRRR boxR04RRLRRRLRRRRR = true := by decide +kernel

theorem areaR04RRLRRRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRLRRRRR boxR04RRLRRRLRRRRR).symm.trans geometryR04RRLRRRLRRRRR) hit

theorem areaR04RRLRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRLRRRR 6 hit with left | right
  · exact areaR04RRLRRRLRRRRL p w left
  · exact areaR04RRLRRRLRRRRR p w right

theorem areaR04RRLRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRLRRR 3 hit with left | right
  · exact areaR04RRLRRRLRRRL p w left
  · exact areaR04RRLRRRLRRRR p w right

theorem areaR04RRLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRLRR 0 hit with left | right
  · exact areaR04RRLRRRLRRL p w left
  · exact areaR04RRLRRRLRRR p w right

theorem areaR04RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRLR 4 hit with left | right
  · exact areaR04RRLRRRLRL p w left
  · exact areaR04RRLRRRLRR p w right

theorem areaR04RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRL 7 hit with left | right
  · exact areaR04RRLRRRLL p w left
  · exact areaR04RRLRRRLR p w right

def boxR04RRLRRRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-14958332363542032),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-14958332363542032),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRRL : EfficientHigh.check ruleR04RRLRRRRL boxR04RRLRRRRL = true := by decide +kernel

theorem areaR04RRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRRL boxR04RRLRRRRL).symm.trans geometryR04RRLRRRRL) hit

def boxR04RRLRRRRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-14958332363542032),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRRRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-14958332363542032),(-8879972565267777,-8745427526400083),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRRRL : EfficientHigh.check ruleR04RRLRRRRRL boxR04RRLRRRRRL = true := by decide +kernel

theorem areaR04RRLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRRRL boxR04RRLRRRRRL).symm.trans geometryR04RRLRRRRRL) hit

def boxR04RRLRRRRRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-14958332363542032),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRRRRL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-14958332363542032),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRRRRLL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-15128313413127737),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRRRRLLL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-15128313413127737),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRRRRLLL : EfficientHigh.check ruleR04RRLRRRRRRLLL boxR04RRLRRRRRRLLL = true := by decide +kernel

theorem areaR04RRLRRRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRRRRLLL boxR04RRLRRRRRRLLL).symm.trans geometryR04RRLRRRRRRLLL) hit

def boxR04RRLRRRRRRLLR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-15128313413127737),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRRRRLLR : EfficientHigh.check ruleR04RRLRRRRRRLLR boxR04RRLRRRRRRLLR = true := by decide +kernel

theorem areaR04RRLRRRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRRRRLLR boxR04RRLRRRRRRLLR).symm.trans geometryR04RRLRRRRRRLLR) hit

theorem areaR04RRLRRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRRRRLL 6 hit with left | right
  · exact areaR04RRLRRRRRRLLL p w left
  · exact areaR04RRLRRRRRRLLR p w right

def boxR04RRLRRRRRRLR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15128313413127737,-14958332363542032),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRRRRLRL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15128313413127737,-14958332363542032),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRRRRLRL : EfficientHigh.check ruleR04RRLRRRRRRLRL boxR04RRLRRRRRRLRL = true := by decide +kernel

theorem areaR04RRLRRRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRRRRLRL boxR04RRLRRRRRRLRL).symm.trans geometryR04RRLRRRRRRLRL) hit

def boxR04RRLRRRRRRLRR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15128313413127737,-14958332363542032),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRRRRLRR : EfficientHigh.check ruleR04RRLRRRRRRLRR boxR04RRLRRRRRRLRR = true := by decide +kernel

theorem areaR04RRLRRRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRRRRLRR boxR04RRLRRRRRRLRR).symm.trans geometryR04RRLRRRRRRLRR) hit

theorem areaR04RRLRRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRRRRLR 6 hit with left | right
  · exact areaR04RRLRRRRRRLRL p w left
  · exact areaR04RRLRRRRRRLRR p w right

theorem areaR04RRLRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRRRRL 3 hit with left | right
  · exact areaR04RRLRRRRRRLL p w left
  · exact areaR04RRLRRRRRRLR p w right

def boxR04RRLRRRRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-14958332363542032),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRRRRRL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-15128313413127737),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRRRRRLL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-15128313413127737),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRRRRRLL : EfficientHigh.check ruleR04RRLRRRRRRRLL boxR04RRLRRRRRRRLL = true := by decide +kernel

theorem areaR04RRLRRRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRRRRRLL boxR04RRLRRRRRRRLL).symm.trans geometryR04RRLRRRRRRRLL) hit

def boxR04RRLRRRRRRRLR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15298294462713442,-15128313413127737),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR04RRLRRRRRRRLR : EfficientHigh.check ruleR04RRLRRRRRRRLR boxR04RRLRRRRRRRLR = true := by decide +kernel

theorem areaR04RRLRRRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRRRRRLR boxR04RRLRRRRRRRLR).symm.trans geometryR04RRLRRRRRRRLR) hit

theorem areaR04RRLRRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRRRRRL 6 hit with left | right
  · exact areaR04RRLRRRRRRRLL p w left
  · exact areaR04RRLRRRRRRRLR p w right

def boxR04RRLRRRRRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15128313413127737,-14958332363542032),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRLRRRRRRRRL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15128313413127737,-14958332363542032),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRRRRRRL : EfficientHigh.check ruleR04RRLRRRRRRRRL boxR04RRLRRRRRRRRL = true := by decide +kernel

theorem areaR04RRLRRRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRRRRRRL boxR04RRLRRRRRRRRL).symm.trans geometryR04RRLRRRRRRRRL) hit

def boxR04RRLRRRRRRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-15128313413127737,-14958332363542032),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRRRRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRRRRRRRRR : EfficientHigh.check ruleR04RRLRRRRRRRRR boxR04RRLRRRRRRRRR = true := by decide +kernel

theorem areaR04RRLRRRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRRRRRRRRR boxR04RRLRRRRRRRRR).symm.trans geometryR04RRLRRRRRRRRR) hit

theorem areaR04RRLRRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRRRRRR 6 hit with left | right
  · exact areaR04RRLRRRRRRRRL p w left
  · exact areaR04RRLRRRRRRRRR p w right

theorem areaR04RRLRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRRRRR 3 hit with left | right
  · exact areaR04RRLRRRRRRRL p w left
  · exact areaR04RRLRRRRRRRR p w right

theorem areaR04RRLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRRRR 0 hit with left | right
  · exact areaR04RRLRRRRRRL p w left
  · exact areaR04RRLRRRRRRR p w right

theorem areaR04RRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRRR 4 hit with left | right
  · exact areaR04RRLRRRRRL p w left
  · exact areaR04RRLRRRRRR p w right

theorem areaR04RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRRR 7 hit with left | right
  · exact areaR04RRLRRRRL p w left
  · exact areaR04RRLRRRRR p w right

theorem areaR04RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRRR 3 hit with left | right
  · exact areaR04RRLRRRL p w left
  · exact areaR04RRLRRRR p w right

theorem areaR04RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLRR 3 hit with left | right
  · exact areaR04RRLRRL p w left
  · exact areaR04RRLRRR p w right

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLR 0 hit with left | right
  · exact areaR04RRLRL p w left
  · exact areaR04RRLRR p w right

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 5 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRL : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRL : EfficientHigh.check ruleR04RRRL boxR04RRRL = true := by decide +kernel

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRL boxR04RRRL).symm.trans geometryR04RRRL) hit

def boxR04RRRR : Box := [(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRL : Box := [(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRL : EfficientHigh.check ruleR04RRRRL boxR04RRRRL = true := by decide +kernel

theorem areaR04RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRL boxR04RRRRL).symm.trans geometryR04RRRRL) hit

def boxR04RRRRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14618370264370623),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLLL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14618370264370623),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRRLLL : EfficientHigh.check ruleR04RRRRRLLL boxR04RRRRRLLL = true := by decide +kernel

theorem areaR04RRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLLL boxR04RRRRRLLL).symm.trans geometryR04RRRRRLLL) hit

def boxR04RRRRRLLR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14618370264370623),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLLRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14618370264370623),(-8879972565267777,-8745427526400083),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RRRRRLLRL : EfficientHigh.check ruleR04RRRRRLLRL boxR04RRRRRLLRL = true := by decide +kernel

theorem areaR04RRRRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLLRL boxR04RRRRRLLRL).symm.trans geometryR04RRRRRLLRL) hit

def boxR04RRRRRLLRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14618370264370623),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLLRRL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14618370264370623),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLLRRLL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14788351313956328),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLLRRLLL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14788351313956328),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRRLLRRLLL : EfficientHigh.check ruleR04RRRRRLLRRLLL boxR04RRRRRLLRRLLL = true := by decide +kernel

theorem areaR04RRRRRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLLRRLLL boxR04RRRRRLLRRLLL).symm.trans geometryR04RRRRRLLRRLLL) hit

def boxR04RRRRRLLRRLLR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14788351313956328),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR04RRRRRLLRRLLR : EfficientHigh.check ruleR04RRRRRLLRRLLR boxR04RRRRRLLRRLLR = true := by decide +kernel

theorem areaR04RRRRRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLLRRLLR boxR04RRRRRLLRRLLR).symm.trans geometryR04RRRRRLLRRLLR) hit

theorem areaR04RRRRRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLLRRLL 6 hit with left | right
  · exact areaR04RRRRRLLRRLLL p w left
  · exact areaR04RRRRRLLRRLLR p w right

def boxR04RRRRRLLRRLR : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14788351313956328,-14618370264370623),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR04RRRRRLLRRLR : EfficientHigh.check ruleR04RRRRRLLRRLR boxR04RRRRRLLRRLR = true := by decide +kernel

theorem areaR04RRRRRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLLRRLR boxR04RRRRRLLRRLR).symm.trans geometryR04RRRRRLLRRLR) hit

theorem areaR04RRRRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLLRRL 3 hit with left | right
  · exact areaR04RRRRRLLRRLL p w left
  · exact areaR04RRRRRLLRRLR p w right

def boxR04RRRRRLLRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14618370264370623),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLLRRRL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14788351313956328),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLLRRRLL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14788351313956328),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRRLLRRRLL : EfficientHigh.check ruleR04RRRRRLLRRRLL boxR04RRRRRLLRRRLL = true := by decide +kernel

theorem areaR04RRRRRLLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLLRRRLL boxR04RRRRRLLRRRLL).symm.trans geometryR04RRRRRLLRRRLL) hit

def boxR04RRRRRLLRRRLR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14788351313956328),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRRLLRRRLR : EfficientHigh.check ruleR04RRRRRLLRRRLR boxR04RRRRRLLRRRLR = true := by decide +kernel

theorem areaR04RRRRRLLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLLRRRLR boxR04RRRRRLLRRRLR).symm.trans geometryR04RRRRRLLRRRLR) hit

theorem areaR04RRRRRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLLRRRL 6 hit with left | right
  · exact areaR04RRRRRLLRRRLL p w left
  · exact areaR04RRRRRLLRRRLR p w right

def boxR04RRRRRLLRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14788351313956328,-14618370264370623),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLLRRRRL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14788351313956328,-14618370264370623),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRRLLRRRRL : EfficientHigh.check ruleR04RRRRRLLRRRRL boxR04RRRRRLLRRRRL = true := by decide +kernel

theorem areaR04RRRRRLLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLLRRRRL boxR04RRRRRLLRRRRL).symm.trans geometryR04RRRRRLLRRRRL) hit

def boxR04RRRRRLLRRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14788351313956328,-14618370264370623),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRRLLRRRRR : EfficientHigh.check ruleR04RRRRRLLRRRRR boxR04RRRRRLLRRRRR = true := by decide +kernel

theorem areaR04RRRRRLLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLLRRRRR boxR04RRRRRLLRRRRR).symm.trans geometryR04RRRRRLLRRRRR) hit

theorem areaR04RRRRRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLLRRRR 6 hit with left | right
  · exact areaR04RRRRRLLRRRRL p w left
  · exact areaR04RRRRRLLRRRRR p w right

theorem areaR04RRRRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLLRRR 3 hit with left | right
  · exact areaR04RRRRRLLRRRL p w left
  · exact areaR04RRRRRLLRRRR p w right

theorem areaR04RRRRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLLRR 0 hit with left | right
  · exact areaR04RRRRRLLRRL p w left
  · exact areaR04RRRRRLLRRR p w right

theorem areaR04RRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLLR 4 hit with left | right
  · exact areaR04RRRRRLLRL p w left
  · exact areaR04RRRRRLLRR p w right

theorem areaR04RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLL 7 hit with left | right
  · exact areaR04RRRRRLLL p w left
  · exact areaR04RRRRRLLR p w right

def boxR04RRRRRLR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14618370264370623,-14278408165199213),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14618370264370623,-14278408165199213),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRRLRL : EfficientHigh.check ruleR04RRRRRLRL boxR04RRRRRLRL = true := by decide +kernel

theorem areaR04RRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLRL boxR04RRRRRLRL).symm.trans geometryR04RRRRRLRL) hit

def boxR04RRRRRLRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14618370264370623,-14278408165199213),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLRRL : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14618370264370623,-14278408165199213),(-8879972565267777,-8745427526400083),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RRRRRLRRL : EfficientHigh.check ruleR04RRRRRLRRL boxR04RRRRRLRRL = true := by decide +kernel

theorem areaR04RRRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLRRL boxR04RRRRRLRRL).symm.trans geometryR04RRRRRLRRL) hit

def boxR04RRRRRLRRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14618370264370623,-14278408165199213),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLRRRL : Box := [(68384298269608258,69563337894946331),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14618370264370623,-14278408165199213),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRRLRRRL : EfficientHigh.check ruleR04RRRRRLRRRL boxR04RRRRRLRRRL = true := by decide +kernel

theorem areaR04RRRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLRRRL boxR04RRRRRLRRRL).symm.trans geometryR04RRRRRLRRRL) hit

def boxR04RRRRRLRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14618370264370623,-14278408165199213),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLRRRRL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14618370264370623,-14448389214784918),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRRRLRRRRLL : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14618370264370623,-14448389214784918),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRRLRRRRLL : EfficientHigh.check ruleR04RRRRRLRRRRLL boxR04RRRRRLRRRRLL = true := by decide +kernel

theorem areaR04RRRRRLRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLRRRRLL boxR04RRRRRLRRRRLL).symm.trans geometryR04RRRRRLRRRRLL) hit

def boxR04RRRRRLRRRRLR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14618370264370623,-14448389214784918),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRRLRRRRLR : EfficientHigh.check ruleR04RRRRRLRRRRLR boxR04RRRRRLRRRRLR = true := by decide +kernel

theorem areaR04RRRRRLRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLRRRRLR boxR04RRRRRLRRRRLR).symm.trans geometryR04RRRRRLRRRRLR) hit

theorem areaR04RRRRRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLRRRRL 6 hit with left | right
  · exact areaR04RRRRRLRRRRLL p w left
  · exact areaR04RRRRRLRRRRLR p w right

def boxR04RRRRRLRRRRR : Box := [(69563337894946331,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14448389214784918,-14278408165199213),(-8745427526400083,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done)

theorem geometryR04RRRRRLRRRRR : EfficientHigh.check ruleR04RRRRRLRRRRR boxR04RRRRRLRRRRR = true := by decide +kernel

theorem areaR04RRRRRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRLRRRRR boxR04RRRRRLRRRRR).symm.trans geometryR04RRRRRLRRRRR) hit

theorem areaR04RRRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLRRRR 3 hit with left | right
  · exact areaR04RRRRRLRRRRL p w left
  · exact areaR04RRRRRLRRRRR p w right

theorem areaR04RRRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLRRR 0 hit with left | right
  · exact areaR04RRRRRLRRRL p w left
  · exact areaR04RRRRRLRRRR p w right

theorem areaR04RRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLRR 4 hit with left | right
  · exact areaR04RRRRRLRRL p w left
  · exact areaR04RRRRRLRRR p w right

theorem areaR04RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRLR 7 hit with left | right
  · exact areaR04RRRRRLRL p w left
  · exact areaR04RRRRRLRR p w right

theorem areaR04RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRRL 3 hit with left | right
  · exact areaR04RRRRRLL p w left
  · exact areaR04RRRRRLR p w right

def boxR04RRRRRR : Box := [(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8879972565267777,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done)

theorem geometryR04RRRRRR : EfficientHigh.check ruleR04RRRRRR boxR04RRRRRR = true := by decide +kernel

theorem areaR04RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRRR boxR04RRRRRR).symm.trans geometryR04RRRRRR) hit

theorem areaR04RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRR 3 hit with left | right
  · exact areaR04RRRRRL p w left
  · exact areaR04RRRRRR p w right

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRR 0 hit with left | right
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
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (768,27488,33,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70152857707615368,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9502624757365302),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,27489,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-13598483966856393,-12725485678672593),(-8889454263779257,-8610882487532389),(-16184851152827412,-14958332363542032),(-10541612397159080,-9077660773070979),(-5439393586742557,-2800669713231548),(-2152720621883098,-1608799637895321)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨5042670014014208,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨20885115541104896,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨46129808482808832,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,27489,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,68384298269608258),(344869090411386463,345753370130390018),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨5042670014014208,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨20885115541104896,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨46129808482808832,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(68384298269608258,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (768,27489,9,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-8954097131390682,-8610882487532389),(-14937287042483329,-13598483966856393),(-10538022487824110,-9100273887231962),(-5439393586742557,-2719696793371279),(-2152720621883098,-1575753304693586)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,27490,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9726881680954201),(-5439393586742557,-2719696793371279),(-2152720621883098,-1132006787937338)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,27490,29,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-9378298025764142),(-1359848396685640,0),(-4305441243766195,-2830852477646215)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,27491,30,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8905490681332398,-8610882487532389),(-14736742111364491,-13598483966856393),(-10763603109415486,-10263764799732292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1635540211042796)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,27491,31,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12918559768513574,-12302429779468395),(-8824390579818650,-8610882487532389),(-14543039048799554,-13598483966856393),(-10763603109415486,-10344426791074289),(-1359848396685640,0),(-2152720621883098,-1720805962067876)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,27491,32,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70152857707615368,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70152857707615368,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9149062643003164,-8879972565267777),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(70152857707615368,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70152857707615368,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8879972565267777,-8745427526400083),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(70152857707615368,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8879972565267777,-8745427526400083),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit

def boxR13RLR : Box := [(70152857707615368,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8879972565267777,-8745427526400083),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨23792987780790272,[9, 6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨16299251468350720,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12556514615370496,[9, 6, 2, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨19408840173416448,[9, 6, 2, 10, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70152857707615368,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8745427526400083,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 5, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (768,27492,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-15144596740530448,-13598483966856393),(-10763603109415486,-10022330066300692),(-1359848396685640,0),(-3112125693093566,-2152720621883098)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,27493,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-16116471378389179,-13598483966856393),(-10763603109415486,-9537614483878239),(-1359848396685640,0),(-2152720621883098,-841297630550721)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,27493,7,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B023
