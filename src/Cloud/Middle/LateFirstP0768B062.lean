import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B062
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70152857707615368,70742377520284405),(343984810692382908,344426950551884685),(3537118876014220,5305678314021330),(-10198862975142295,-9518938776799475),(-7265432098855454,-6996342021120067),(-10198862975142295,-9518938776799475),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,36006,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01LLL : Box := [(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit

def boxR01LLR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨42889874239302912,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12591038561756928,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11976223853288704,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4600457383579392,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01RLL : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01RLLL : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR01RLLL : FullHigh.Rule := .corner [⟨⟨40847323728905984,[9, 6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨10648910203645440,[9, 6, 2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨20561360105376512,[9, 6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01RLLL : EfficientHigh.check ruleR01RLLL boxR01RLLL = true := by decide +kernel

theorem areaR01RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLL boxR01RLLL).symm.trans geometryR01RLLL) hit

def boxR01RLLR : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01RLLRL : Box := [(66026219018932111,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLLRL : EfficientHigh.check ruleR01RLLRL boxR01RLLRL = true := by decide +kernel

theorem areaR01RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRL boxR01RLLRL).symm.trans geometryR01RLLRL) hit

def boxR01RLLRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RLLRR : FullHigh.Rule := .corner [⟨⟨30488089838910720,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨15838075807376896,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨14291987077125632,[6, 2, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨11439441314514688,[6, 2, 1, 5, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR01RLLRR : EfficientHigh.check ruleR01RLLRR boxR01RLLRR = true := by decide +kernel

theorem areaR01RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRR boxR01RLLRR).symm.trans geometryR01RLLRR) hit

theorem areaR01RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLR 0 hit with left | right
  · exact areaR01RLLRL p w left
  · exact areaR01RLLRR p w right

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLL 8 hit with left | right
  · exact areaR01RLLL p w left
  · exact areaR01RLLR p w right

def boxR01RLR : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01RLRL : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR01RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 8, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLRL : EfficientHigh.check ruleR01RLRL boxR01RLRL = true := by decide +kernel

theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRL boxR01RLRL).symm.trans geometryR01RLRL) hit

def boxR01RLRR : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01RLRRL : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLRRL : EfficientHigh.check ruleR01RLRRL boxR01RLRRL = true := by decide +kernel

theorem areaR01RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRRL boxR01RLRRL).symm.trans geometryR01RLRRL) hit

def boxR01RLRRR : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RLRRR : FullHigh.Rule := .corner [⟨⟨901579231758336,[6, 2, 1, 11, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨33629613945289472,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨15221131268930304,[6, 2, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨22305269591949824,[6, 2, 1, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR01RLRRR : EfficientHigh.check ruleR01RLRRR boxR01RLRRR = true := by decide +kernel

theorem areaR01RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRRR boxR01RLRRR).symm.trans geometryR01RLRRR) hit

theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRR 0 hit with left | right
  · exact areaR01RLRRL p w left
  · exact areaR01RLRRR p w right

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 8 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01RRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01RRLL : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR01RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) .done .done))

theorem geometryR01RRLL : EfficientHigh.check ruleR01RRLL boxR01RRLL = true := by decide +kernel

theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLL boxR01RRLL).symm.trans geometryR01RRLL) hit

def boxR01RRLR : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01RRLRL : Box := [(66026219018932111,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01RRLRLL : Box := [(66026219018932111,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-10198862975142295),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RRLRLL : EfficientHigh.check ruleR01RRLRLL boxR01RRLRLL = true := by decide +kernel

theorem areaR01RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRLL boxR01RRLRLL).symm.trans geometryR01RRLRLL) hit

def boxR01RRLRLR : Box := [(66026219018932111,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10198862975142295,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RRLRLR : FullHigh.Rule := .corner [⟨⟨42889874239302912,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12591038561756928,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11976223853288704,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4600457383579392,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR01RRLRLR : EfficientHigh.check ruleR01RRLRLR boxR01RRLRLR = true := by decide +kernel

theorem areaR01RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRLR boxR01RRLRLR).symm.trans geometryR01RRLRLR) hit

theorem areaR01RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRL 5 hit with left | right
  · exact areaR01RRLRLL p w left
  · exact areaR01RRLRLR p w right

def boxR01RRLRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01RRLRRL : Box := [(68384298269608258,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-10198862975142295),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RRLRRL : FullHigh.Rule := .corner [⟨⟨42889874239302912,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12591038561756928,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11976223853288704,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4600457383579392,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,3) (.branch (1,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done))

theorem geometryR01RRLRRL : EfficientHigh.check ruleR01RRLRRL boxR01RRLRRL = true := by decide +kernel

theorem areaR01RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRL boxR01RRLRRL).symm.trans geometryR01RRLRRL) hit

def boxR01RRLRRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10198862975142295,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01RRLRRRL : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10198862975142295,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RRLRRRL : FullHigh.Rule := .corner [⟨⟨42889874239302912,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12591038561756928,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11976223853288704,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4600457383579392,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLRRRL : EfficientHigh.check ruleR01RRLRRRL boxR01RRLRRRL = true := by decide +kernel

theorem areaR01RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRL boxR01RRLRRRL).symm.trans geometryR01RRLRRRL) hit

def boxR01RRLRRRR : Box := [(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10198862975142295,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RRLRRRR : FullHigh.Rule := .corner [⟨⟨38110683889948416,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨33946910147979520,[6, 2, 1, 3, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RRLRRRR : EfficientHigh.check ruleR01RRLRRRR boxR01RRLRRRR = true := by decide +kernel

theorem areaR01RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRR boxR01RRLRRRR).symm.trans geometryR01RRLRRRR) hit

theorem areaR01RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRR 0 hit with left | right
  · exact areaR01RRLRRRL p w left
  · exact areaR01RRLRRRR p w right

theorem areaR01RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRR 5 hit with left | right
  · exact areaR01RRLRRL p w left
  · exact areaR01RRLRRR p w right

theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLR 0 hit with left | right
  · exact areaR01RRLRL p w left
  · exact areaR01RRLRR p w right

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 8 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right

def boxR01RRR : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨42889874239302912,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12591038561756928,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11976223853288704,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4600457383579392,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,3) .done .done) .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (768,36037,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨9986847756585216,[6, 2, 10, 1, 3, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨62070746281342720,[6, 2, 1, 3, 4, 12, 0, 9]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,0) (.branch (0,3) (.branch (2,0) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (1,3) .done .done)))) .done) .done)) .done)

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,36086,10,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-7479166181771017,-6799241983428197),(-8216902548098435,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,-171920051887271)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨27194843467080192,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨44862750570847744,[2, 1, 3, 5, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (768,36110,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8486939102331511,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04L : Box := [(70742377520284405,71331897332953441),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8486939102331511,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04LL : Box := [(70742377520284405,71331897332953441),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-7139204082599607),(-8486939102331511,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨9946838674948608,[0, 6, 2, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨54875721310665472,[6, 2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,.terminal⟩,⟨⟨7235034052313856,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit

def boxR04LR : Box := [(70742377520284405,71331897332953441),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7139204082599607,-6799241983428197),(-8486939102331511,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨17359037661787392,[6, 2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16190312790011392,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15638049071138304,[0, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨15183807473475840,[1, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7686387041515008,[2, 1, 3, 5, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(71331897332953441,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8486939102331511,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨17359037661787392,[6, 2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16190312790011392,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15638049071138304,[0, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨15183807473475840,[1, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7686387041515008,[2, 1, 3, 5, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (768,36110,7,0) = some boxR04 := by native_decide

def boxR05 : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8501011950447118,-7534522176590841),(-9178976677628066,-8839014578456656),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨38111508335694080,[0, 6, 2, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨33946085702233856,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,36119,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-6996342021120067,-6727251943384680),(-8159090380113836,-6799241983428197),(-8072702332061615,-7803612254326228),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨21470911351294208,[0, 6, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨50586682686633728,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,36148,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-6727251943384680,-6458161865649292),(-8159090380113836,-6799241983428197),(-7803612254326228,-7534522176590841),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 10, 1, 3, 5, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,36159,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8839014578456656,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨14682747356294400,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨31331223463116800,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17263728063141376,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨8779895155375360,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,36220,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-5381801554707744,-4305441243766195),(-7479166181771017,-6799241983428197),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨26320865452476160,[2, 1, 11, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨45736728585451776,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,36233,9,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,71331897332953441),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-7534522176590841,-6458161865649292),(-8159090380113836,-7479166181771017),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10L : Box := [(70742377520284405,71331897332953441),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-7534522176590841,-6458161865649292),(-8159090380113836,-7479166181771017),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LL : Box := [(70742377520284405,71331897332953441),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-7534522176590841,-6458161865649292),(-8159090380113836,-7819128280942427),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨71316443445544704,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨741150592383232,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(70742377520284405,71331897332953441),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-7534522176590841,-6458161865649292),(-7819128280942427,-7479166181771017),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LRL : Box := [(70742377520284405,71331897332953441),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-5099431487571148),(-7534522176590841,-6458161865649292),(-7819128280942427,-7479166181771017),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LRLL : Box := [(70742377520284405,71331897332953441),(341331971535372243,343100530973379353),(3537118876014220,5305678314021330),(-5439393586742557,-5099431487571148),(-7534522176590841,-6458161865649292),(-7819128280942427,-7479166181771017),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LRLLL : Box := [(70742377520284405,71331897332953441),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-5439393586742557,-5099431487571148),(-7534522176590841,-6458161865649292),(-7819128280942427,-7479166181771017),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LRLLL : FullHigh.Rule := .corner [⟨⟨71316443445544704,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨741150592383232,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LRLLL : EfficientHigh.check ruleR10LRLLL boxR10LRLLL = true := by decide +kernel

theorem areaR10LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLL boxR10LRLLL).symm.trans geometryR10LRLLL) hit

def boxR10LRLLR : Box := [(70742377520284405,71331897332953441),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(-5439393586742557,-5099431487571148),(-7534522176590841,-6458161865649292),(-7819128280942427,-7479166181771017),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LRLLRL : Box := [(70742377520284405,71037137426618923),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(-5439393586742557,-5099431487571148),(-7534522176590841,-6458161865649292),(-7819128280942427,-7479166181771017),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LRLLRLL : Box := [(70742377520284405,71037137426618923),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(-5439393586742557,-5099431487571148),(-7534522176590841,-6458161865649292),(-7819128280942427,-7479166181771017),(-8610882487532389,-8341792409797002),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR10LRLLRLL : EfficientHigh.check ruleR10LRLLRLL boxR10LRLLRLL = true := by decide +kernel

theorem areaR10LRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRLL boxR10LRLLRLL).symm.trans geometryR10LRLLRLL) hit

def boxR10LRLLRLR : Box := [(70742377520284405,71037137426618923),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(-5439393586742557,-5099431487571148),(-7534522176590841,-6458161865649292),(-7819128280942427,-7479166181771017),(-8341792409797002,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LRLLRLR : FullHigh.Rule := .corner [⟨⟨71316443445544704,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨741150592383232,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LRLLRLR : EfficientHigh.check ruleR10LRLLRLR boxR10LRLLRLR = true := by decide +kernel

theorem areaR10LRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRLR boxR10LRLLRLR).symm.trans geometryR10LRLLRLR) hit

theorem areaR10LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLRL 6 hit with left | right
  · exact areaR10LRLLRLL p w left
  · exact areaR10LRLLRLR p w right

def boxR10LRLLRR : Box := [(71037137426618923,71331897332953441),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(-5439393586742557,-5099431487571148),(-7534522176590841,-6458161865649292),(-7819128280942427,-7479166181771017),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LRLLRR : FullHigh.Rule := .corner [⟨⟨71316443445544704,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨741150592383232,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LRLLRR : EfficientHigh.check ruleR10LRLLRR boxR10LRLLRR = true := by decide +kernel

theorem areaR10LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRR boxR10LRLLRR).symm.trans geometryR10LRLLRR) hit

theorem areaR10LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLR 0 hit with left | right
  · exact areaR10LRLLRL p w left
  · exact areaR10LRLLRR p w right

theorem areaR10LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLL 1 hit with left | right
  · exact areaR10LRLLL p w left
  · exact areaR10LRLLR p w right

def boxR10LRLR : Box := [(70742377520284405,71331897332953441),(341331971535372243,343100530973379353),(5305678314021330,7074237752028440),(-5439393586742557,-5099431487571148),(-7534522176590841,-6458161865649292),(-7819128280942427,-7479166181771017),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR10LRLR : EfficientHigh.check ruleR10LRLR boxR10LRLR = true := by decide +kernel

theorem areaR10LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLR boxR10LRLR).symm.trans geometryR10LRLR) hit

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRL 2 hit with left | right
  · exact areaR10LRLL p w left
  · exact areaR10LRLR p w right

def boxR10LRR : Box := [(70742377520284405,71331897332953441),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-7534522176590841,-6458161865649292),(-7819128280942427,-7479166181771017),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨71316443445544704,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨741150592383232,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,71331897332953441),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-7534522176590841,-6458161865649292),(-8159090380113836,-7479166181771017),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨71316443445544704,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨741150592383232,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (768,36249,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8109991416400302,-7534522176590841),(-6799241983428197,-5439393586742557),(-8610882487532389,-6990467886054093),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,36258,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8839014578456656),(-6458161865649292,-5919981710178518),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR12LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8839014578456656),(-6458161865649292,-5919981710178518),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 5, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit

def boxR12LR : Box := [(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8839014578456656),(-6458161865649292,-5919981710178518),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 4, 0]⟩,(.rotate 6 .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8839014578456656,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (2,0) .done (.branch (0,0) .done .done)))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (768,36357,15,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (768,36359,11,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-2690900777353873,-2421810699618486),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14L : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-4079545190056918),(-2690900777353873,-2421810699618486),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14LL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-4759469388399738),(-2690900777353873,-2421810699618486),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14LLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-5099431487571148),(-2690900777353873,-2421810699618486),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14LLLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-5099431487571148),(-2690900777353873,-2421810699618486),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LLLL : EfficientHigh.check ruleR14LLLL boxR14LLLL = true := by decide +kernel

theorem areaR14LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLLL boxR14LLLL).symm.trans geometryR14LLLL) hit

def boxR14LLLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-5099431487571148),(-2690900777353873,-2421810699618486),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LLLR : EfficientHigh.check ruleR14LLLR boxR14LLLR = true := by decide +kernel

theorem areaR14LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLLR boxR14LLLR).symm.trans geometryR14LLLR) hit

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLL 8 hit with left | right
  · exact areaR14LLLL p w left
  · exact areaR14LLLR p w right

def boxR14LLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-5099431487571148,-4759469388399738),(-2690900777353873,-2421810699618486),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14LLRL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-5099431487571148,-4759469388399738),(-2690900777353873,-2421810699618486),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LLRL : EfficientHigh.check ruleR14LLRL boxR14LLRL = true := by decide +kernel

theorem areaR14LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRL boxR14LLRL).symm.trans geometryR14LLRL) hit

def boxR14LLRR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-5099431487571148,-4759469388399738),(-2690900777353873,-2421810699618486),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LLRR : EfficientHigh.check ruleR14LLRR boxR14LLRR = true := by decide +kernel

theorem areaR14LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRR boxR14LLRR).symm.trans geometryR14LLRR) hit

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLR 8 hit with left | right
  · exact areaR14LLRL p w left
  · exact areaR14LLRR p w right

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-4759469388399738,-4079545190056918),(-2690900777353873,-2421810699618486),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-2690900777353873,-2421810699618486),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (768,36438,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨5876148624341504,[7, 1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨57678018090853120,[7, 1, 3, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨8503427322733312,[7, 1, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,36583,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B062
