import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0753B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR00RRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR00RRLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR00RRLLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR00RRLLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLLL : EfficientHigh.check ruleR00RRLLL boxR00RRLLL = true := by decide +kernel

theorem areaR00RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLL boxR00RRLLL).symm.trans geometryR00RRLLL) hit

def boxR00RRLLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR00RRLLRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR00RRLLRLL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR00RRLLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLLRLL : EfficientHigh.check ruleR00RRLLRLL boxR00RRLLRLL = true := by decide +kernel

theorem areaR00RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRLL boxR00RRLLRLL).symm.trans geometryR00RRLLRLL) hit

def boxR00RRLLRLR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR00RRLLRLRL : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR00RRLLRLRLL : Box := [(70742377520284405,73100456770960552),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR00RRLLRLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLLRLRLL : EfficientHigh.check ruleR00RRLLRLRLL boxR00RRLLRLRLL = true := by decide +kernel

theorem areaR00RRLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRLRLL boxR00RRLLRLRLL).symm.trans geometryR00RRLLRLRLL) hit

def boxR00RRLLRLRLR : Box := [(73100456770960552,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR00RRLLRLRLRL : Box := [(73100456770960552,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-9149062643003164,-8610882487532389)]

def boxR00RRLLRLRLRLL : Box := [(73100456770960552,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,19037877553598947),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-9149062643003164,-8610882487532389)]

def ruleR00RRLLRLRLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLLRLRLRLL : EfficientHigh.check ruleR00RRLLRLRLRLL boxR00RRLLRLRLRLL = true := by decide +kernel

theorem areaR00RRLLRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRLRLRLL boxR00RRLLRLRLRLL).symm.trans geometryR00RRLLRLRLRLL) hit

def boxR00RRLLRLRLRLR : Box := [(73100456770960552,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(19037877553598947,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-9149062643003164,-8610882487532389)]

def boxR00RRLLRLRLRLRL : Box := [(73100456770960552,75458536021636699),(325414936593308252,332489174345336692),(219301370312881648,221069929750888758),(19037877553598947,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-9149062643003164,-8610882487532389)]

def ruleR00RRLLRLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 9, 3, 1, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLRLRLRLRL : EfficientHigh.check ruleR00RRLLRLRLRLRL boxR00RRLLRLRLRLRL = true := by decide +kernel

theorem areaR00RRLLRLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRLRLRLRL boxR00RRLLRLRLRLRL).symm.trans geometryR00RRLLRLRLRLRL) hit

def boxR00RRLLRLRLRLRR : Box := [(73100456770960552,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,221069929750888758),(19037877553598947,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-9149062643003164,-8610882487532389)]

def ruleR00RRLLRLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 9, 3, 1, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR00RRLLRLRLRLRR : EfficientHigh.check ruleR00RRLLRLRLRLRR boxR00RRLLRLRLRLRR = true := by decide +kernel

theorem areaR00RRLLRLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRLRLRLRR boxR00RRLLRLRLRLRR).symm.trans geometryR00RRLLRLRLRLRR) hit

theorem areaR00RRLLRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRLRLRLR 1 hit with left | right
  · exact areaR00RRLLRLRLRLRL p w left
  · exact areaR00RRLLRLRLRLRR p w right

theorem areaR00RRLLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRLRLRL 3 hit with left | right
  · exact areaR00RRLLRLRLRLL p w left
  · exact areaR00RRLLRLRLRLR p w right

def boxR00RRLLRLRLRR : Box := [(73100456770960552,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR00RRLLRLRLRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLLRLRLRR : EfficientHigh.check ruleR00RRLLRLRLRR boxR00RRLLRLRLRR = true := by decide +kernel

theorem areaR00RRLLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRLRLRR boxR00RRLLRLRLRR).symm.trans geometryR00RRLLRLRLRR) hit

theorem areaR00RRLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRLRLR 7 hit with left | right
  · exact areaR00RRLLRLRLRL p w left
  · exact areaR00RRLLRLRLRR p w right

theorem areaR00RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRLRL 0 hit with left | right
  · exact areaR00RRLLRLRLL p w left
  · exact areaR00RRLLRLRLR p w right

def boxR00RRLLRLRR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR00RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 9, 3, 1, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLLRLRR : EfficientHigh.check ruleR00RRLLRLRR boxR00RRLLRLRR = true := by decide +kernel

theorem areaR00RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRLRR boxR00RRLLRLRR).symm.trans geometryR00RRLLRLRR) hit

theorem areaR00RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRLR 6 hit with left | right
  · exact areaR00RRLLRLRL p w left
  · exact areaR00RRLLRLRR p w right

theorem areaR00RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRL 0 hit with left | right
  · exact areaR00RRLLRLL p w left
  · exact areaR00RRLLRLR p w right

def boxR00RRLLRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(221069929750888758,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR00RRLLRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLLRR : EfficientHigh.check ruleR00RRLLRR boxR00RRLLRR = true := by decide +kernel

theorem areaR00RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRR boxR00RRLLRR).symm.trans geometryR00RRLLRR) hit

theorem areaR00RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLR 2 hit with left | right
  · exact areaR00RRLLRL p w left
  · exact areaR00RRLLRR p w right

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLL 8 hit with left | right
  · exact areaR00RRLLL p w left
  · exact areaR00RRLLR p w right

def boxR00RRLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR00RRLR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLR : EfficientHigh.check ruleR00RRLR boxR00RRLR = true := by decide +kernel

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLR boxR00RRLR).symm.trans geometryR00RRLR) hit

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 7 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (753,403,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-16865252102226785,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 11, 2, 9, 1]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (753,403,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 11, 2, 9, 1]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (753,403,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389)]

def boxR03RL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR03RRL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR03RRLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR03RRLLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR03RRLLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03RRLLL : EfficientHigh.check ruleR03RRLLL boxR03RRLLL = true := by decide +kernel

theorem areaR03RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLL boxR03RRLLL).symm.trans geometryR03RRLLL) hit

def boxR03RRLLR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR03RRLLRL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR03RRLLRLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR03RRLLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03RRLLRLL : EfficientHigh.check ruleR03RRLLRLL boxR03RRLLRLL = true := by decide +kernel

theorem areaR03RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLRLL boxR03RRLLRLL).symm.trans geometryR03RRLLRLL) hit

def boxR03RRLLRLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR03RRLLRLRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR03RRLLRLRLL : Box := [(70742377520284405,73100456770960552),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR03RRLLRLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03RRLLRLRLL : EfficientHigh.check ruleR03RRLLRLRLL boxR03RRLLRLRLL = true := by decide +kernel

theorem areaR03RRLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLRLRLL boxR03RRLLRLRLL).symm.trans geometryR03RRLLRLRLL) hit

def boxR03RRLLRLRLR : Box := [(73100456770960552,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR03RRLLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 9, 3, 4, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03RRLLRLRLR : EfficientHigh.check ruleR03RRLLRLRLR boxR03RRLLRLRLR = true := by decide +kernel

theorem areaR03RRLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLRLRLR boxR03RRLLRLRLR).symm.trans geometryR03RRLLRLRLR) hit

theorem areaR03RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLLRLRL 0 hit with left | right
  · exact areaR03RRLLRLRLL p w left
  · exact areaR03RRLLRLRLR p w right

def boxR03RRLLRLRR : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR03RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 7, 12, 9, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03RRLLRLRR : EfficientHigh.check ruleR03RRLLRLRR boxR03RRLLRLRR = true := by decide +kernel

theorem areaR03RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLRLRR boxR03RRLLRLRR).symm.trans geometryR03RRLLRLRR) hit

theorem areaR03RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLLRLR 4 hit with left | right
  · exact areaR03RRLLRLRL p w left
  · exact areaR03RRLLRLRR p w right

theorem areaR03RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLLRL 0 hit with left | right
  · exact areaR03RRLLRLL p w left
  · exact areaR03RRLLRLR p w right

def boxR03RRLLRR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(221069929750888758,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR03RRLLRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03RRLLRR : EfficientHigh.check ruleR03RRLLRR boxR03RRLLRR = true := by decide +kernel

theorem areaR03RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLRR boxR03RRLLRR).symm.trans geometryR03RRLLRR) hit

theorem areaR03RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLLR 2 hit with left | right
  · exact areaR03RRLLRL p w left
  · exact areaR03RRLLRR p w right

theorem areaR03RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLL 8 hit with left | right
  · exact areaR03RRLLL p w left
  · exact areaR03RRLLR p w right

def boxR03RRLR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR03RRLR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03RRLR : EfficientHigh.check ruleR03RRLR boxR03RRLR = true := by decide +kernel

theorem areaR03RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLR boxR03RRLR).symm.trans geometryR03RRLR) hit

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRL 7 hit with left | right
  · exact areaR03RRLL p w left
  · exact areaR03RRLR p w right

def boxR03RRR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (753,403,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 11, 2, 9, 1]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (753,403,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 11, 2, 9, 1]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (753,403,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR06RRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR06RRLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR06RRLLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR06RRLLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06RRLLL : EfficientHigh.check ruleR06RRLLL boxR06RRLLL = true := by decide +kernel

theorem areaR06RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLL boxR06RRLLL).symm.trans geometryR06RRLLL) hit

def boxR06RRLLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR06RRLLRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR06RRLLRLL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR06RRLLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06RRLLRLL : EfficientHigh.check ruleR06RRLLRLL boxR06RRLLRLL = true := by decide +kernel

theorem areaR06RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRLL boxR06RRLLRLL).symm.trans geometryR06RRLLRLL) hit

def boxR06RRLLRLR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR06RRLLRLRL : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR06RRLLRLRLL : Box := [(70742377520284405,73100456770960552),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR06RRLLRLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06RRLLRLRLL : EfficientHigh.check ruleR06RRLLRLRLL boxR06RRLLRLRLL = true := by decide +kernel

theorem areaR06RRLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRLRLL boxR06RRLLRLRLL).symm.trans geometryR06RRLLRLRLL) hit

def boxR06RRLLRLRLR : Box := [(73100456770960552,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR06RRLLRLRLRL : Box := [(73100456770960552,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-9149062643003164,-8610882487532389)]

def ruleR06RRLLRLRLRL : FullHigh.Rule := .corner [⟨⟨26187373143681792,[9, 1, 4, 0, 11, 2]⟩,.terminal⟩,⟨⟨22782019343022080,[11, 2, 9, 3, 10, 0]⟩,.terminal⟩,⟨⟨23088201551224064,[11, 2, 12, 9, 3, 10, 0]⟩,.terminal⟩] .done

theorem geometryR06RRLLRLRLRL : EfficientHigh.check ruleR06RRLLRLRLRL boxR06RRLLRLRLRL = true := by decide +kernel

theorem areaR06RRLLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRLRLRL boxR06RRLLRLRLRL).symm.trans geometryR06RRLLRLRLRL) hit

def boxR06RRLLRLRLRR : Box := [(73100456770960552,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR06RRLLRLRLRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06RRLLRLRLRR : EfficientHigh.check ruleR06RRLLRLRLRR boxR06RRLLRLRLRR = true := by decide +kernel

theorem areaR06RRLLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRLRLRR boxR06RRLLRLRLRR).symm.trans geometryR06RRLLRLRLRR) hit

theorem areaR06RRLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRLRLR 7 hit with left | right
  · exact areaR06RRLLRLRLRL p w left
  · exact areaR06RRLLRLRLRR p w right

theorem areaR06RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRLRL 0 hit with left | right
  · exact areaR06RRLLRLRLL p w left
  · exact areaR06RRLLRLRLR p w right

def boxR06RRLLRLRR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR06RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 7, 12, 9, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06RRLLRLRR : EfficientHigh.check ruleR06RRLLRLRR boxR06RRLLRLRR = true := by decide +kernel

theorem areaR06RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRLRR boxR06RRLLRLRR).symm.trans geometryR06RRLLRLRR) hit

theorem areaR06RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRLR 4 hit with left | right
  · exact areaR06RRLLRLRL p w left
  · exact areaR06RRLLRLRR p w right

theorem areaR06RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRL 0 hit with left | right
  · exact areaR06RRLLRLL p w left
  · exact areaR06RRLLRLR p w right

def boxR06RRLLRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(221069929750888758,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR06RRLLRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06RRLLRR : EfficientHigh.check ruleR06RRLLRR boxR06RRLLRR = true := by decide +kernel

theorem areaR06RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRR boxR06RRLLRR).symm.trans geometryR06RRLLRR) hit

theorem areaR06RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLR 2 hit with left | right
  · exact areaR06RRLLRL p w left
  · exact areaR06RRLLRR p w right

theorem areaR06RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLL 8 hit with left | right
  · exact areaR06RRLLL p w left
  · exact areaR06RRLLR p w right

def boxR06RRLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR06RRLR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06RRLR : EfficientHigh.check ruleR06RRLR boxR06RRLR = true := by decide +kernel

theorem areaR06RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLR boxR06RRLR).symm.trans geometryR06RRLR) hit

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRL 7 hit with left | right
  · exact areaR06RRLL p w left
  · exact areaR06RRLR p w right

def boxR06RRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (753,403,8,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR07RRL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR07RRRL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR07RRRLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR07RRRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07RRRLL : EfficientHigh.check ruleR07RRRLL boxR07RRRLL = true := by decide +kernel

theorem areaR07RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRLL boxR07RRRLL).symm.trans geometryR07RRRLL) hit

def boxR07RRRLR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR07RRRLRL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR07RRRLRL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07RRRLRL : EfficientHigh.check ruleR07RRRLRL boxR07RRRLRL = true := by decide +kernel

theorem areaR07RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRLRL boxR07RRRLRL).symm.trans geometryR07RRRLRL) hit

def boxR07RRRLRR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR07RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 12, 9, 1, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRRLRR : EfficientHigh.check ruleR07RRRLRR boxR07RRRLRR = true := by decide +kernel

theorem areaR07RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRLRR boxR07RRRLRR).symm.trans geometryR07RRRLRR) hit

theorem areaR07RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRLR 2 hit with left | right
  · exact areaR07RRRLRL p w left
  · exact areaR07RRRLRR p w right

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRL 8 hit with left | right
  · exact areaR07RRRLL p w left
  · exact areaR07RRRLR p w right

def boxR07RRRR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR07RRRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07RRRR : EfficientHigh.check ruleR07RRRR boxR07RRRR = true := by decide +kernel

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRR boxR07RRRR).symm.trans geometryR07RRRR) hit

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 7 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (753,403,9,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389)]

def boxR08RL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR08RRL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 9, 1, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done))) .done)

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (753,403,10,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389)]

def boxR09RL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR09RRL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR09RRLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR09RRLLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR09RRLLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR09RRLLL : EfficientHigh.check ruleR09RRLLL boxR09RRLLL = true := by decide +kernel

theorem areaR09RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLL boxR09RRLLL).symm.trans geometryR09RRLLL) hit

def boxR09RRLLR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR09RRLLRL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR09RRLLRLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR09RRLLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR09RRLLRLL : EfficientHigh.check ruleR09RRLLRLL boxR09RRLLRLL = true := by decide +kernel

theorem areaR09RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRLL boxR09RRLLRLL).symm.trans geometryR09RRLLRLL) hit

def boxR09RRLLRLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR09RRLLRLRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR09RRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 12, 9, 3, 1, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR09RRLLRLRL : EfficientHigh.check ruleR09RRLLRLRL boxR09RRLLRLRL = true := by decide +kernel

theorem areaR09RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRLRL boxR09RRLLRLRL).symm.trans geometryR09RRLLRLRL) hit

def boxR09RRLLRLRR : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR09RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 3, 1, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLRLRR : EfficientHigh.check ruleR09RRLLRLRR boxR09RRLLRLRR = true := by decide +kernel

theorem areaR09RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRLRR boxR09RRLLRLRR).symm.trans geometryR09RRLLRLRR) hit

theorem areaR09RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLRLR 6 hit with left | right
  · exact areaR09RRLLRLRL p w left
  · exact areaR09RRLLRLRR p w right

theorem areaR09RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLRL 0 hit with left | right
  · exact areaR09RRLLRLL p w left
  · exact areaR09RRLLRLR p w right

def boxR09RRLLRR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(221069929750888758,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR09RRLLRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR09RRLLRR : EfficientHigh.check ruleR09RRLLRR boxR09RRLLRR = true := by decide +kernel

theorem areaR09RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRR boxR09RRLLRR).symm.trans geometryR09RRLLRR) hit

theorem areaR09RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLR 2 hit with left | right
  · exact areaR09RRLLRL p w left
  · exact areaR09RRLLRR p w right

theorem areaR09RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLL 8 hit with left | right
  · exact areaR09RRLLL p w left
  · exact areaR09RRLLR p w right

def boxR09RRLR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR09RRLR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR09RRLR : EfficientHigh.check ruleR09RRLR boxR09RRLR = true := by decide +kernel

theorem areaR09RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLR boxR09RRLR).symm.trans geometryR09RRLR) hit

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRL 7 hit with left | right
  · exact areaR09RRLL p w left
  · exact areaR09RRLR p w right

def boxR09RRR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (753,403,11,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR10RRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR10RRRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR10RRRLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR10RRRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10RRRLL : EfficientHigh.check ruleR10RRRLL boxR10RRRLL = true := by decide +kernel

theorem areaR10RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLL boxR10RRRLL).symm.trans geometryR10RRRLL) hit

def boxR10RRRLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR10RRRLRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR10RRRLRL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10RRRLRL : EfficientHigh.check ruleR10RRRLRL boxR10RRRLRL = true := by decide +kernel

theorem areaR10RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRL boxR10RRRLRL).symm.trans geometryR10RRRLRL) hit

def boxR10RRRLRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR10RRRLRRL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR10RRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 4, 0, 11, 2]⟩,.terminal⟩] .done

theorem geometryR10RRRLRRL : EfficientHigh.check ruleR10RRRLRRL boxR10RRRLRRL = true := by decide +kernel

theorem areaR10RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRRL boxR10RRRLRRL).symm.trans geometryR10RRRLRRL) hit

def boxR10RRRLRRR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR10RRRLRRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10RRRLRRR : EfficientHigh.check ruleR10RRRLRRR boxR10RRRLRRR = true := by decide +kernel

theorem areaR10RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRRR boxR10RRRLRRR).symm.trans geometryR10RRRLRRR) hit

theorem areaR10RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRLRR 0 hit with left | right
  · exact areaR10RRRLRRL p w left
  · exact areaR10RRRLRRR p w right

theorem areaR10RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRLR 2 hit with left | right
  · exact areaR10RRRLRL p w left
  · exact areaR10RRRLRR p w right

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRL 8 hit with left | right
  · exact areaR10RRRLL p w left
  · exact areaR10RRRLR p w right

def boxR10RRRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR10RRRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10RRRR : EfficientHigh.check ruleR10RRRR boxR10RRRR = true := by decide +kernel

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRR boxR10RRRR).symm.trans geometryR10RRRR) hit

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 7 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (753,403,13,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13619768699271285,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13619768699271285,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13619768699271285,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13619768699271285,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13619768699271285,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR11RRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-13619768699271285,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13619768699271285,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR11RRRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13619768699271285,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def ruleR11RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 4, 0, 11, 2]⟩,.terminal⟩] .done

theorem geometryR11RRRL : EfficientHigh.check ruleR11RRRL boxR11RRRL = true := by decide +kernel

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRL boxR11RRRL).symm.trans geometryR11RRRL) hit

def boxR11RRRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13619768699271285,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR11RRRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR11RRRR : EfficientHigh.check ruleR11RRRR boxR11RRRR = true := by decide +kernel

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRR boxR11RRRR).symm.trans geometryR11RRRR) hit

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 7 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (753,403,14,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def boxR12L : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389)]

def boxR12RL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR12RRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR12RRLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR12RRLLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR12RRLLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12RRLLL : EfficientHigh.check ruleR12RRLLL boxR12RRLLL = true := by decide +kernel

theorem areaR12RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLL boxR12RRLLL).symm.trans geometryR12RRLLL) hit

def boxR12RRLLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR12RRLLRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR12RRLLRLL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR12RRLLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12RRLLRLL : EfficientHigh.check ruleR12RRLLRLL boxR12RRLLRLL = true := by decide +kernel

theorem areaR12RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRLL boxR12RRLLRLL).symm.trans geometryR12RRLLRLL) hit

def boxR12RRLLRLR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR12RRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 9, 3, 1, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRLLRLR : EfficientHigh.check ruleR12RRLLRLR boxR12RRLLRLR = true := by decide +kernel

theorem areaR12RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRLR boxR12RRLLRLR).symm.trans geometryR12RRLLRLR) hit

theorem areaR12RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRL 0 hit with left | right
  · exact areaR12RRLLRLL p w left
  · exact areaR12RRLLRLR p w right

def boxR12RRLLRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(221069929750888758,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR12RRLLRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12RRLLRR : EfficientHigh.check ruleR12RRLLRR boxR12RRLLRR = true := by decide +kernel

theorem areaR12RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRR boxR12RRLLRR).symm.trans geometryR12RRLLRR) hit

theorem areaR12RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLR 2 hit with left | right
  · exact areaR12RRLLRL p w left
  · exact areaR12RRLLRR p w right

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLL 8 hit with left | right
  · exact areaR12RRLLL p w left
  · exact areaR12RRLLR p w right

def boxR12RRLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR12RRLR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12RRLR : EfficientHigh.check ruleR12RRLR boxR12RRLR = true := by decide +kernel

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLR boxR12RRLR).symm.trans geometryR12RRLR) hit

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 7 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (753,403,15,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def boxR13L : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389)]

def boxR13RL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR13RRL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR13RRLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR13RRLLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR13RRLLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13RRLLL : EfficientHigh.check ruleR13RRLLL boxR13RRLLL = true := by decide +kernel

theorem areaR13RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLL boxR13RRLLL).symm.trans geometryR13RRLLL) hit

def boxR13RRLLR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR13RRLLRL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR13RRLLRLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR13RRLLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13RRLLRLL : EfficientHigh.check ruleR13RRLLRLL boxR13RRLLRLL = true := by decide +kernel

theorem areaR13RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLL boxR13RRLLRLL).symm.trans geometryR13RRLLRLL) hit

def boxR13RRLLRLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR13RRLLRLRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR13RRLLRLRLL : Box := [(70742377520284405,73100456770960552),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR13RRLLRLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13RRLLRLRLL : EfficientHigh.check ruleR13RRLLRLRLL boxR13RRLLRLRLL = true := by decide +kernel

theorem areaR13RRLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLRLL boxR13RRLLRLRLL).symm.trans geometryR13RRLLRLRLL) hit

def boxR13RRLLRLRLR : Box := [(73100456770960552,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR13RRLLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 7, 12, 9, 3, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,1) (.branch (0,0) (.branch (2,0) (.branch (1,1) .done .done) .done) .done) .done))

theorem geometryR13RRLLRLRLR : EfficientHigh.check ruleR13RRLLRLRLR boxR13RRLLRLRLR = true := by decide +kernel

theorem areaR13RRLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLRLR boxR13RRLLRLRLR).symm.trans geometryR13RRLLRLRLR) hit

theorem areaR13RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRLRL 0 hit with left | right
  · exact areaR13RRLLRLRLL p w left
  · exact areaR13RRLLRLRLR p w right

def boxR13RRLLRLRR : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR13RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 12, 9, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RRLLRLRR : EfficientHigh.check ruleR13RRLLRLRR boxR13RRLLRLRR = true := by decide +kernel

theorem areaR13RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLRR boxR13RRLLRLRR).symm.trans geometryR13RRLLRLRR) hit

theorem areaR13RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRLR 4 hit with left | right
  · exact areaR13RRLLRLRL p w left
  · exact areaR13RRLLRLRR p w right

theorem areaR13RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRL 0 hit with left | right
  · exact areaR13RRLLRLL p w left
  · exact areaR13RRLLRLR p w right

def boxR13RRLLRR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(221069929750888758,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR13RRLLRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13RRLLRR : EfficientHigh.check ruleR13RRLLRR boxR13RRLLRR = true := by decide +kernel

theorem areaR13RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRR boxR13RRLLRR).symm.trans geometryR13RRLLRR) hit

theorem areaR13RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLR 2 hit with left | right
  · exact areaR13RRLLRL p w left
  · exact areaR13RRLLRR p w right

theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLL 8 hit with left | right
  · exact areaR13RRLLL p w left
  · exact areaR13RRLLR p w right

def boxR13RRLR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR13RRLR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13RRLR : EfficientHigh.check ruleR13RRLR boxR13RRLR = true := by decide +kernel

theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLR boxR13RRLR).symm.trans geometryR13RRLR) hit

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 7 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right

def boxR13RRR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (753,403,17,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def boxR14L : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389)]

def boxR14RL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR14RRL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR14RRLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR14RRLLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR14RRLLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14RRLLL : EfficientHigh.check ruleR14RRLLL boxR14RRLLL = true := by decide +kernel

theorem areaR14RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLL boxR14RRLLL).symm.trans geometryR14RRLLL) hit

def boxR14RRLLR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR14RRLLRL : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR14RRLLRLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR14RRLLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14RRLLRLL : EfficientHigh.check ruleR14RRLLRLL boxR14RRLLRLL = true := by decide +kernel

theorem areaR14RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRLL boxR14RRLLRLL).symm.trans geometryR14RRLLRLL) hit

def boxR14RRLLRLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR14RRLLRLRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR14RRLLRLRLL : Box := [(70742377520284405,73100456770960552),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR14RRLLRLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14RRLLRLRLL : EfficientHigh.check ruleR14RRLLRLRLL boxR14RRLLRLRLL = true := by decide +kernel

theorem areaR14RRLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRLRLL boxR14RRLLRLRLL).symm.trans geometryR14RRLLRLRLL) hit

def boxR14RRLLRLRLR : Box := [(73100456770960552,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR14RRLLRLRLRL : Box := [(73100456770960552,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-9149062643003164,-8610882487532389)]

def ruleR14RRLLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 8, 3, 5, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLLRLRLRL : EfficientHigh.check ruleR14RRLLRLRLRL boxR14RRLLRLRLRL = true := by decide +kernel

theorem areaR14RRLLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRLRLRL boxR14RRLLRLRLRL).symm.trans geometryR14RRLLRLRLRL) hit

def boxR14RRLLRLRLRR : Box := [(73100456770960552,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR14RRLLRLRLRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14RRLLRLRLRR : EfficientHigh.check ruleR14RRLLRLRLRR boxR14RRLLRLRLRR = true := by decide +kernel

theorem areaR14RRLLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRLRLRR boxR14RRLLRLRLRR).symm.trans geometryR14RRLLRLRLRR) hit

theorem areaR14RRLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLRLRLR 7 hit with left | right
  · exact areaR14RRLLRLRLRL p w left
  · exact areaR14RRLLRLRLRR p w right

theorem areaR14RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLRLRL 0 hit with left | right
  · exact areaR14RRLLRLRLL p w left
  · exact areaR14RRLLRLRLR p w right

def boxR14RRLLRLRR : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR14RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 4, 0, 11, 2]⟩,.terminal⟩] .done

theorem geometryR14RRLLRLRR : EfficientHigh.check ruleR14RRLLRLRR boxR14RRLLRLRR = true := by decide +kernel

theorem areaR14RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRLRR boxR14RRLLRLRR).symm.trans geometryR14RRLLRLRR) hit

theorem areaR14RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLRLR 4 hit with left | right
  · exact areaR14RRLLRLRL p w left
  · exact areaR14RRLLRLRR p w right

theorem areaR14RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLRL 0 hit with left | right
  · exact areaR14RRLLRLL p w left
  · exact areaR14RRLLRLR p w right

def boxR14RRLLRR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(221069929750888758,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR14RRLLRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14RRLLRR : EfficientHigh.check ruleR14RRLLRR boxR14RRLLRR = true := by decide +kernel

theorem areaR14RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRR boxR14RRLLRR).symm.trans geometryR14RRLLRR) hit

theorem areaR14RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLR 2 hit with left | right
  · exact areaR14RRLLRL p w left
  · exact areaR14RRLLRR p w right

theorem areaR14RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLL 8 hit with left | right
  · exact areaR14RRLLL p w left
  · exact areaR14RRLLR p w right

def boxR14RRLR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR14RRLR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14RRLR : EfficientHigh.check ruleR14RRLR boxR14RRLR = true := by decide +kernel

theorem areaR14RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLR boxR14RRLR).symm.trans geometryR14RRLR) hit

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRL 7 hit with left | right
  · exact areaR14RRLL p w left
  · exact areaR14RRLR p w right

def boxR14RRR : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (753,403,18,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]

def boxR15L : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389)]

def boxR15RL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR15RRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def boxR15RRLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR15RRLLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR15RRLLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR15RRLLL : EfficientHigh.check ruleR15RRLLL boxR15RRLLL = true := by decide +kernel

theorem areaR15RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLL boxR15RRLLL).symm.trans geometryR15RRLLL) hit

def boxR15RRLLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR15RRLLRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR15RRLLRLL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR15RRLLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR15RRLLRLL : EfficientHigh.check ruleR15RRLLRLL boxR15RRLLRLL = true := by decide +kernel

theorem areaR15RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRLL boxR15RRLLRLL).symm.trans geometryR15RRLLRLL) hit

def boxR15RRLLRLR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR15RRLLRLRL : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR15RRLLRLRLL : Box := [(70742377520284405,73100456770960552),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR15RRLLRLRLL : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR15RRLLRLRLL : EfficientHigh.check ruleR15RRLLRLRLL boxR15RRLLRLRLL = true := by decide +kernel

theorem areaR15RRLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRLRLL boxR15RRLLRLRLL).symm.trans geometryR15RRLLRLRLL) hit

def boxR15RRLLRLRLR : Box := [(73100456770960552,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR15RRLLRLRLRL : Box := [(73100456770960552,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-9149062643003164,-8610882487532389)]

def ruleR15RRLLRLRLRL : FullHigh.Rule := .corner [⟨⟨26187373143681792,[9, 1, 4, 0, 11, 2]⟩,.terminal⟩,⟨⟨22782019343022080,[11, 2, 9, 3, 10, 0]⟩,.terminal⟩,⟨⟨23088201551224064,[11, 2, 12, 9, 3, 10, 0]⟩,.terminal⟩] .done

theorem geometryR15RRLLRLRLRL : EfficientHigh.check ruleR15RRLLRLRLRL boxR15RRLLRLRLRL = true := by decide +kernel

theorem areaR15RRLLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRLRLRL boxR15RRLLRLRLRL).symm.trans geometryR15RRLLRLRLRL) hit

def boxR15RRLLRLRLRR : Box := [(73100456770960552,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR15RRLLRLRLRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR15RRLLRLRLRR : EfficientHigh.check ruleR15RRLLRLRLRR boxR15RRLLRLRLRR = true := by decide +kernel

theorem areaR15RRLLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRLRLRR boxR15RRLLRLRLRR).symm.trans geometryR15RRLLRLRLRR) hit

theorem areaR15RRLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLLRLRLR 7 hit with left | right
  · exact areaR15RRLLRLRLRL p w left
  · exact areaR15RRLLRLRLRR p w right

theorem areaR15RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLLRLRL 0 hit with left | right
  · exact areaR15RRLLRLRLL p w left
  · exact areaR15RRLLRLRLR p w right

def boxR15RRLLRLRR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR15RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 7, 12, 9, 3, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR15RRLLRLRR : EfficientHigh.check ruleR15RRLLRLRR boxR15RRLLRLRR = true := by decide +kernel

theorem areaR15RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRLRR boxR15RRLLRLRR).symm.trans geometryR15RRLLRLRR) hit

theorem areaR15RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLLRLR 4 hit with left | right
  · exact areaR15RRLLRLRL p w left
  · exact areaR15RRLLRLRR p w right

theorem areaR15RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLLRL 0 hit with left | right
  · exact areaR15RRLLRLL p w left
  · exact areaR15RRLLRLR p w right

def boxR15RRLLRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(221069929750888758,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR15RRLLRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR15RRLLRR : EfficientHigh.check ruleR15RRLLRR boxR15RRLLRR = true := by decide +kernel

theorem areaR15RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRR boxR15RRLLRR).symm.trans geometryR15RRLLRR) hit

theorem areaR15RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLLR 2 hit with left | right
  · exact areaR15RRLLRL p w left
  · exact areaR15RRLLRR p w right

theorem areaR15RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLL 8 hit with left | right
  · exact areaR15RRLLL p w left
  · exact areaR15RRLLR p w right

def boxR15RRLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR15RRLR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR15RRLR : EfficientHigh.check ruleR15RRLR boxR15RRLR = true := by decide +kernel

theorem areaR15RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLR boxR15RRLR).symm.trans geometryR15RRLR) hit

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRL 7 hit with left | right
  · exact areaR15RRLL p w left
  · exact areaR15RRLR p w right

def boxR15RRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨1737534682450688,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨30057400317099008,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17685232712067584,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1525708058449152,[11, 2, 12, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21051718267861504,[12, 9, 3, 10, 0, 11, 2]⟩,(.cut 3 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (753,403,19,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0753B000
