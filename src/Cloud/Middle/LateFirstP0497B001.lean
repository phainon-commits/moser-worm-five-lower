import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0497B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-15930587285353298,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-15930587285353298,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-15930587285353298,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-15930587285353298,-8610882487532389),(0,5439393586742556),(-10763603109415486,-9687242798473938)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-15930587285353298,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR00RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-15930587285353298,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-15930587285353298,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR00RRRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15930587285353298,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 8, 2, 12, 9, 3, 4]⟩,(.cut 0 5 true (.side 11 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,0),(0,5439393586742556),(-15930587285353298,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 8, 12, 9, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 4 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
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

theorem source_R00 : stationaryView.lookup (497,435,7,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-10763603109415486,-9687242798473938)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR01RRRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR01RRRLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR01RRRLLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR01RRRLLLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR01RRRLLLL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLLLL : EfficientHigh.check ruleR01RRRLLLL boxR01RRRLLLL = true := by decide +kernel

theorem areaR01RRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLLL boxR01RRRLLLL).symm.trans geometryR01RRRLLLL) hit

def boxR01RRRLLLR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR01RRRLLLRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-16625391106648972,-12618136797090681),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR01RRRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 8, 12, 9, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01RRRLLLRL : EfficientHigh.check ruleR01RRRLLLRL boxR01RRRLLLRL = true := by decide +kernel

theorem areaR01RRRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLLRL boxR01RRRLLLRL).symm.trans geometryR01RRRLLLRL) hit

def boxR01RRRLLLRR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12618136797090681,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR01RRRLLLRRL : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12618136797090681,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR01RRRLLLRRL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLLLRRL : EfficientHigh.check ruleR01RRRLLLRRL boxR01RRRLLLRRL = true := by decide +kernel

theorem areaR01RRRLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLLRRL boxR01RRRLLLRRL).symm.trans geometryR01RRRLLLRRL) hit

def boxR01RRRLLLRRR : Box := [(73100456770960552,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12618136797090681,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR01RRRLLLRRRL : Box := [(73100456770960552,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12618136797090681,-8610882487532389),(0,2719696793371278),(-9149062643003164,-8610882487532389)]

def ruleR01RRRLLLRRRL : FullHigh.Rule := .corner [⟨⟨23088201551224064,[11, 2, 12, 9, 3, 10, 0]⟩,.terminal⟩,⟨⟨26187373143681792,[4, 0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22782019343022080,[11, 2, 9, 3, 10, 0]⟩,.terminal⟩] .done

theorem geometryR01RRRLLLRRRL : EfficientHigh.check ruleR01RRRLLLRRRL boxR01RRRLLLRRRL = true := by decide +kernel

theorem areaR01RRRLLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLLRRRL boxR01RRRLLLRRRL).symm.trans geometryR01RRRLLLRRRL) hit

def boxR01RRRLLLRRRR : Box := [(73100456770960552,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,221069929750888758),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12618136797090681,-8610882487532389),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR01RRRLLLRRRR : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLLLRRRR : EfficientHigh.check ruleR01RRRLLLRRRR boxR01RRRLLLRRRR = true := by decide +kernel

theorem areaR01RRRLLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLLRRRR boxR01RRRLLLRRRR).symm.trans geometryR01RRRLLLRRRR) hit

theorem areaR01RRRLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLLLRRR 7 hit with left | right
  · exact areaR01RRRLLLRRRL p w left
  · exact areaR01RRRLLLRRRR p w right

theorem areaR01RRRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLLLRR 0 hit with left | right
  · exact areaR01RRRLLLRRL p w left
  · exact areaR01RRRLLLRRR p w right

theorem areaR01RRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLLLR 6 hit with left | right
  · exact areaR01RRRLLLRL p w left
  · exact areaR01RRRLLLRR p w right

theorem areaR01RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLLL 0 hit with left | right
  · exact areaR01RRRLLLL p w left
  · exact areaR01RRRLLLR p w right

def boxR01RRRLLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(221069929750888758,222838489188895868),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR01RRRLLR : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLLR : EfficientHigh.check ruleR01RRRLLR boxR01RRRLLR = true := by decide +kernel

theorem areaR01RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLR boxR01RRRLLR).symm.trans geometryR01RRRLLR) hit

theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLL 2 hit with left | right
  · exact areaR01RRRLLL p w left
  · exact areaR01RRRLLR p w right

def boxR01RRRLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR01RRRLR : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLR : EfficientHigh.check ruleR01RRRLR boxR01RRRLR = true := by decide +kernel

theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLR boxR01RRRLR).symm.trans geometryR01RRRLR) hit

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 2 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right

def boxR01RRRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 8, 12, 9, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := by decide +kernel

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 4 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (497,435,8,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444833195037143,-8610882487532389),(10878787173485113,16318180760227669),(-17026178326991689,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444833195037143,-8610882487532389),(10878787173485113,16318180760227669),(-17026178326991689,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444833195037143,-8610882487532389),(10878787173485113,16318180760227669),(-17026178326991689,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444833195037143,-8610882487532389),(10878787173485113,16318180760227669),(-17026178326991689,-8610882487532389),(0,5439393586742556),(-10763603109415486,-9687242798473938)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444833195037143,-8610882487532389),(10878787173485113,16318180760227669),(-17026178326991689,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR02RRL : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444833195037143,-8610882487532389),(10878787173485113,16318180760227669),(-17026178326991689,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444833195037143,-8610882487532389),(10878787173485113,16318180760227669),(-17026178326991689,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR02RRRL : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444833195037143,-8610882487532389),(10878787173485113,16318180760227669),(-17026178326991689,-12818530407262039),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR02RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 8, 9, 3, 1, 6]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRL : EfficientHigh.check ruleR02RRRL boxR02RRRL = true := by decide +kernel

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRL boxR02RRRL).symm.trans geometryR02RRRL) hit

def boxR02RRRR : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444833195037143,-8610882487532389),(10878787173485113,16318180760227669),(-12818530407262039,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR02RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 3, 1, 6]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRR : EfficientHigh.check ruleR02RRRR boxR02RRRR = true := by decide +kernel

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRR boxR02RRRR).symm.trans geometryR02RRRR) hit

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 6 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (497,435,9,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]

def boxR03RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-10763603109415486,-9687242798473938)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR03RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR03RRRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR03RRRLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR03RRRLL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRLL : EfficientHigh.check ruleR03RRRLL boxR03RRRLL = true := by decide +kernel

theorem areaR03RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLL boxR03RRRLL).symm.trans geometryR03RRRLL) hit

def boxR03RRRLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR03RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 9, 1, 4]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRLR : EfficientHigh.check ruleR03RRRLR boxR03RRRLR = true := by decide +kernel

theorem areaR03RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLR boxR03RRRLR).symm.trans geometryR03RRRLR) hit

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRL 2 hit with left | right
  · exact areaR03RRRLL p w left
  · exact areaR03RRRLR p w right

def boxR03RRRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR03RRRRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR03RRRRL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRRL : EfficientHigh.check ruleR03RRRRL boxR03RRRRL = true := by decide +kernel

theorem areaR03RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRL boxR03RRRRL).symm.trans geometryR03RRRRL) hit

def boxR03RRRRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR03RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 12, 9, 1, 5, 6]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03RRRRR : EfficientHigh.check ruleR03RRRRR boxR03RRRRR = true := by decide +kernel

theorem areaR03RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRR boxR03RRRRR).symm.trans geometryR03RRRRR) hit

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRR 2 hit with left | right
  · exact areaR03RRRRL p w left
  · exact areaR03RRRRR p w right

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 6 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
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

theorem source_R03 : stationaryView.lookup (497,435,10,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13250109638977013,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13250109638977013,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13250109638977013,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13250109638977013,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-10763603109415486,-9687242798473938)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13250109638977013,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR04RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13250109638977013,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13250109638977013,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR04RRRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13250109638977013,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR04RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 9, 1, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRL : EfficientHigh.check ruleR04RRRL boxR04RRRL = true := by decide +kernel

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRL boxR04RRRL).symm.trans geometryR04RRRL) hit

def boxR04RRRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13250109638977013,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR04RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 9, 1, 5, 6]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRR : EfficientHigh.check ruleR04RRRR boxR04RRRR = true := by decide +kernel

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRR boxR04RRRR).symm.trans geometryR04RRRR) hit

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 6 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (497,435,11,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-9100260916865035),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 9, 3, 6, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (497,664,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(223722768907899423,224607048626902978),(13598483966856391,16318180760227669),(-11032693187150874,-10763603109415486),(8159090380113834,10878787173485113),(-14398517455893324,-12916323731298583),(0,2719696793371278),(-4305441243766195,-4036351166030808)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 9, 1, 6, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (497,1102,0,0) = some boxR06 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0497B001
