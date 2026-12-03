import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0625B012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(336026293221350912,337794852659358022),(7074237752028440,8842797190035550),(16318180760227669,16658142859399078),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR00L : Box := [(68384298269608258,70742377520284405),(336026293221350912,337794852659358022),(7074237752028440,7958517471031995),(16318180760227669,16658142859399078),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR00LL : Box := [(68384298269608258,70742377520284405),(336026293221350912,337794852659358022),(7074237752028440,7958517471031995),(16318180760227669,16658142859399078),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨54139276740383744,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨11523069840804352,[5, 0, 9, 6, 2, 7, 10, 11]⟩,.terminal⟩,⟨⟨6395247456739840,[4, 0, 9, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(68384298269608258,70742377520284405),(336026293221350912,337794852659358022),(7074237752028440,7958517471031995),(16318180760227669,16658142859399078),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR00LRL : Box := [(68384298269608258,70742377520284405),(336026293221350912,336910572940354467),(7074237752028440,7958517471031995),(16318180760227669,16658142859399078),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨54139276740383744,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨11523069840804352,[5, 0, 9, 6, 2, 7, 10, 11]⟩,.terminal⟩,⟨⟨6395247456739840,[4, 0, 9, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit

def boxR00LRR : Box := [(68384298269608258,70742377520284405),(336910572940354467,337794852659358022),(7074237752028440,7958517471031995),(16318180760227669,16658142859399078),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR00LRRL : Box := [(68384298269608258,70742377520284405),(336910572940354467,337794852659358022),(7074237752028440,7958517471031995),(16318180760227669,16658142859399078),(-7534522176590841,-6458161865649292),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR00LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00LRRL : EfficientHigh.check ruleR00LRRL boxR00LRRL = true := by decide +kernel

theorem areaR00LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRL boxR00LRRL).symm.trans geometryR00LRRL) hit

def boxR00LRRR : Box := [(68384298269608258,70742377520284405),(336910572940354467,337794852659358022),(7074237752028440,7958517471031995),(16318180760227669,16658142859399078),(-7534522176590841,-6458161865649292),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR00LRRR : FullHigh.Rule := .corner [⟨⟨54139276740383744,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨11523069840804352,[5, 0, 9, 6, 2, 7, 10, 11]⟩,.terminal⟩,⟨⟨6395247456739840,[4, 0, 9, 2, 7, 3]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,70742377520284405),(336026293221350912,337794852659358022),(7958517471031995,8842797190035550),(16318180760227669,16658142859399078),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨54139276740383744,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨11523069840804352,[5, 0, 9, 6, 2, 7, 10, 11]⟩,.terminal⟩,⟨⟨6395247456739840,[4, 0, 9, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (625,9248,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨13882022620549376,[0, 9, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨58175571417378560,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (625,9252,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(318340698841279812,321877817717294032),(10611356628042660,12379916066049770),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(318340698841279812,321877817717294032),(10611356628042660,11495636347046215),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(68384298269608258,70742377520284405),(318340698841279812,321877817717294032),(10611356628042660,11495636347046215),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit

def boxR02LR : Box := [(68384298269608258,70742377520284405),(318340698841279812,321877817717294032),(10611356628042660,11495636347046215),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(68384298269608258,70742377520284405),(318340698841279812,321877817717294032),(10611356628042660,11053496487544437),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02LRLL : Box := [(68384298269608258,70742377520284405),(318340698841279812,321877817717294032),(10611356628042660,11053496487544437),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02LRLLL : Box := [(68384298269608258,69563337894946331),(318340698841279812,321877817717294032),(10611356628042660,11053496487544437),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR02LRLLL : EfficientHigh.check ruleR02LRLLL boxR02LRLLL = true := by decide +kernel

theorem areaR02LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLLL boxR02LRLLL).symm.trans geometryR02LRLLL) hit

def boxR02LRLLR : Box := [(69563337894946331,70742377520284405),(318340698841279812,321877817717294032),(10611356628042660,11053496487544437),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02LRLLRL : Box := [(69563337894946331,70742377520284405),(318340698841279812,321877817717294032),(10611356628042660,11053496487544437),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR02LRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR02LRLLRL : EfficientHigh.check ruleR02LRLLRL boxR02LRLLRL = true := by decide +kernel

theorem areaR02LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLLRL boxR02LRLLRL).symm.trans geometryR02LRLLRL) hit

def boxR02LRLLRR : Box := [(69563337894946331,70742377520284405),(318340698841279812,321877817717294032),(10611356628042660,11053496487544437),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR02LRLLRR : FullHigh.Rule := .corner [⟨⟨56439307985124608,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨8690863491073536,[0, 9, 7, 1, 3, 11, 5]⟩,.terminal⟩,⟨⟨6927422561729792,[0, 9, 2, 1, 3, 11, 5]⟩,.terminal⟩] .done

theorem geometryR02LRLLRR : EfficientHigh.check ruleR02LRLLRR boxR02LRLLRR = true := by decide +kernel

theorem areaR02LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLLRR boxR02LRLLRR).symm.trans geometryR02LRLLRR) hit

theorem areaR02LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRLLR 8 hit with left | right
  · exact areaR02LRLLRL p w left
  · exact areaR02LRLLRR p w right

theorem areaR02LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRLL 0 hit with left | right
  · exact areaR02LRLLL p w left
  · exact areaR02LRLLR p w right

def boxR02LRLR : Box := [(68384298269608258,70742377520284405),(318340698841279812,321877817717294032),(10611356628042660,11053496487544437),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR02LRLR : EfficientHigh.check ruleR02LRLR boxR02LRLR = true := by decide +kernel

theorem areaR02LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLR boxR02LRLR).symm.trans geometryR02LRLR) hit

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRL 3 hit with left | right
  · exact areaR02LRLL p w left
  · exact areaR02LRLR p w right

def boxR02LRR : Box := [(68384298269608258,70742377520284405),(318340698841279812,321877817717294032),(11053496487544437,11495636347046215),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(68384298269608258,70742377520284405),(318340698841279812,321877817717294032),(11495636347046215,12379916066049770),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (625,9384,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098),(0,2719696793371278),(-4305441243766195,-1875360854367947),(2719696793371278,5439393586742556),(-2188090091916615,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (625,9528,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-2342769643854370),(2719696793371278,5439393586742556),(-2270219175873224,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (625,9528,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-4305441243766195,-2783878132092890),(2719696793371278,5439393586742556),(-1902854429373119,0)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (625,9528,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1993182226379363),(0,2719696793371278),(-3900393257888015,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (625,9528,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-4305441243766195,-2495871134482696),(0,2719696793371278),(-3571921597769882,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (625,9528,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-6275046945952288,-4305441243766195),(0,2719696793371278),(-3892214000388770,0)]

def boxR08L : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-6275046945952288,-4305441243766195),(0,2719696793371278),(-3892214000388770,0)]

def boxR08LL : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-6275046945952288,-4305441243766195),(0,2719696793371278),(-3892214000388770,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(3399620991714097,4079545190056917),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-6275046945952288,-4305441243766195),(0,2719696793371278),(-3892214000388770,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-2959990855089260,-2690900777353873),(0,2719696793371278),(-6275046945952288,-4305441243766195),(0,2719696793371278),(-3892214000388770,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (625,9562,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,5439393586742556),(-4305441243766195,0)]

def boxR09LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,5439393586742556),(-4305441243766195,0)]

def boxR09LLL : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,5439393586742556),(-4305441243766195,0)]

def boxR09LLLL : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,2719696793371278),(-4305441243766195,0)]

def boxR09LLLLL : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,3399620991714097),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,2719696793371278),(-4305441243766195,0)]

def boxR09LLLLLL : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,2719696793371278),(-4305441243766195,0)]

def ruleR09LLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR09LLLLLL : EfficientHigh.check ruleR09LLLLLL boxR09LLLLLL = true := by decide +kernel

theorem areaR09LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLLLL boxR09LLLLLL).symm.trans geometryR09LLLLLL) hit

def boxR09LLLLLR : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(0,7074237752028440),(3059658892542687,3399620991714097),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,2719696793371278),(-4305441243766195,0)]

def ruleR09LLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LLLLLR : EfficientHigh.check ruleR09LLLLLR boxR09LLLLLR = true := by decide +kernel

theorem areaR09LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLLLR boxR09LLLLLR).symm.trans geometryR09LLLLLR) hit

theorem areaR09LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLLLL 3 hit with left | right
  · exact areaR09LLLLLL p w left
  · exact areaR09LLLLLR p w right

def boxR09LLLLR : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(0,7074237752028440),(3399620991714097,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,2719696793371278),(-4305441243766195,0)]

def ruleR09LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LLLLR : EfficientHigh.check ruleR09LLLLR boxR09LLLLR = true := by decide +kernel

theorem areaR09LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLLR boxR09LLLLR).symm.trans geometryR09LLLLR) hit

theorem areaR09LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLLL 3 hit with left | right
  · exact areaR09LLLLL p w left
  · exact areaR09LLLLR p w right

def boxR09LLLR : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1774721615654875),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR09LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR09LLLR : EfficientHigh.check ruleR09LLLR boxR09LLLR = true := by decide +kernel

theorem areaR09LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLR boxR09LLLR).symm.trans geometryR09LLLR) hit

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLL 7 hit with left | right
  · exact areaR09LLLL p w left
  · exact areaR09LLLR p w right

def boxR09LLR : Box := [(62489100142917890,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 0 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (625,9562,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,-450829057674236),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (625,9562,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(4079545190056917,5439393586742556),(-2690900777353873,-2152720621883098),(0,2589692283647900),(-4305441243766195,-2838280174439645),(2719696793371278,5439393586742556),(-1849798422882993,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (625,9564,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(4079545190056917,5439393586742556),(-2690900777353873,-2152720621883098),(0,2719696793371278),(-4305441243766195,-2521184967268220),(0,2719696793371278),(-3500719327373185,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (625,9564,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,-38766985592405),(0,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,-38766985592405),(0,5439393586742556),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,-38766985592405),(0,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-38766985592405),(0,5439393586742556),(-4305441243766195,0)]

def boxR13RLL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(2719696793371278,5439393586742556),(-4305441243766195,-38766985592405),(0,5439393586742556),(-4305441243766195,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit

def boxR13RLR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-38766985592405),(0,5439393586742556),(-4305441243766195,0)]

def boxR13RLRL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-38766985592405),(0,2719696793371278),(-4305441243766195,0)]

def ruleR13RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR13RLRL : EfficientHigh.check ruleR13RLRL boxR13RLRL = true := by decide +kernel

theorem areaR13RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRL boxR13RLRL).symm.trans geometryR13RLRL) hit

def boxR13RLRR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-38766985592405),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13RLRRL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-38766985592405),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRL : EfficientHigh.check ruleR13RLRRL boxR13RLRRL = true := by decide +kernel

theorem areaR13RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRL boxR13RLRRL).symm.trans geometryR13RLRRL) hit

def boxR13RLRRR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-38766985592405),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRR : EfficientHigh.check ruleR13RLRRR boxR13RLRRR = true := by decide +kernel

theorem areaR13RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRR boxR13RLRRR).symm.trans geometryR13RLRRR) hit

theorem areaR13RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRR 8 hit with left | right
  · exact areaR13RLRRL p w left
  · exact areaR13RLRRR p w right

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLR 7 hit with left | right
  · exact areaR13RLRL p w left
  · exact areaR13RLRR p w right

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,-38766985592405),(0,5439393586742556),(-4305441243766195,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (625,9564,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,3537118876014220),(4079545190056917,5439393586742556),(-3779063401622893,-2152720621883098),(0,2719696793371278),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-1076360310941549,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨59984820786713344,[2, 7, 1, 3, 4, 5, 0]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1743251756226560,[0, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1425627351369728,[7, 1, 11, 8, 4, 5, 12, 0, 6, 2]⟩,(.cut 0 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨216696410399488,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8604090213352448,[2, 1, 8, 4, 5, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨83107519866368,[2, 10, 11, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (625,9573,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1669230739135229),(0,5439393586742556),(-4305441243766195,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (625,9608,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0625B012
