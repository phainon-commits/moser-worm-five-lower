import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0241B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12523479419546667,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12523479419546667,-11643541264481077),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR00LL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12523479419546667,-11643541264481077),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 1, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12523479419546667,-11643541264481077),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR00LRL : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12523479419546667,-12083510342013872),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR00LRLL : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12523479419546667,-12083510342013872),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR00LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 1, 3, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LRLL : EfficientHigh.check ruleR00LRLL boxR00LRLL = true := by decide +kernel

theorem areaR00LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLL boxR00LRLL).symm.trans geometryR00LRLL) hit

def boxR00LRLR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12523479419546667,-12083510342013872),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR00LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LRLR : EfficientHigh.check ruleR00LRLR boxR00LRLR = true := by decide +kernel

theorem areaR00LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLR boxR00LRLR).symm.trans geometryR00LRLR) hit

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRL 2 hit with left | right
  · exact areaR00LRLL p w left
  · exact areaR00LRLR p w right

def boxR00LRR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12083510342013872,-11643541264481077),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR00LRRL : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12083510342013872,-11643541264481077),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR00LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 1, 3, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LRRL : EfficientHigh.check ruleR00LRRL boxR00LRRL = true := by decide +kernel

theorem areaR00LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRL boxR00LRRL).symm.trans geometryR00LRRL) hit

def boxR00LRRR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12083510342013872,-11643541264481077),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR00LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 1, 3, 7, 4, 10]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LRRR : EfficientHigh.check ruleR00LRRR boxR00LRRR = true := by decide +kernel

theorem areaR00LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRR boxR00LRRR).symm.trans geometryR00LRRR) hit

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRR 2 hit with left | right
  · exact areaR00LRRL p w left
  · exact areaR00LRRR p w right

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-11643541264481077,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (241,264,9,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(14445335436467586,16318180760227669),(-9643837465553311,-8610882487532389),(10878787173485113,13717823952662157),(-12916323731298583,-12378143575827809),(0,1866476153023071),(-8610882487532389,-7074221868756258)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 9, 1, 7, 10]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (241,271,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(13247172571444026,16318180760227669),(-10269528686679387,-8610882487532389),(10878787173485113,13862009757180170),(-12916323731298583,-11408654764907672),(0,5439393586742556),(-4305441243766195,-2274407163238707)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (241,271,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12117357054941382,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 9, 1, 7, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 9 true) .terminal (.cut 0 4 true (.side 7 true) .terminal .terminal)))⟩] (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done .done)) .done)))

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (241,282,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-6169777286246339,-4305441243766195),(0,5439393586742556),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 1, 3, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (241,359,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-6740663663074988,-4305441243766195),(0,5439393586742556),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (241,359,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-7311549319327697,-4305441243766195),(0,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (241,359,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(99039328528398163,106113566280426603),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(99039328528398163,106113566280426603),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 9, 3, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(68384298269608258,70742377520284405),(99039328528398163,106113566280426603),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (241,1176,1,0) = some boxR07 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0241B001
