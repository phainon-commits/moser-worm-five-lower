import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0369B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(58951981266903670,60131020892241743),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨30961071505344000,[10, 11, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨18734317133823232,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨15257767593929216,[4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7104437804831488,[4, 12, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(60131020892241743,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(60131020892241743,60720540704910780),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨30961071505344000,[10, 11, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨18734317133823232,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨15257767593929216,[4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7104437804831488,[4, 12, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(60720540704910780,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00RRL : Box := [(60720540704910780,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(60720540704910780,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (369,2665,13,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7907934716958548,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8840030680604581),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (369,2672,11,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(207805733965835432,208247873825337209),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨40177767473723392,[10, 1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20105318729455872,[10, 1, 11, 6, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11774507834748672,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(63668139768255964,66026219018932111),(208247873825337209,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(208247873825337209,208468943755088098),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨40177767473723392,[10, 1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20105318729455872,[10, 1, 11, 6, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11774507834748672,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(63668139768255964,66026219018932111),(208468943755088098,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(208468943755088098,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-2018175583015405)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨40177767473723392,[10, 1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20105318729455872,[10, 1, 11, 6, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11774507834748672,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) .done .done)))))

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(208468943755088098,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2018175583015405,-1883630544147711)]

def boxR02RRRL : Box := [(63668139768255964,66026219018932111),(208468943755088098,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2018175583015405,-1883630544147711)]

def boxR02RRRLL : Box := [(63668139768255964,66026219018932111),(208468943755088098,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2018175583015405,-1950903063581558)]

def boxR02RRRLLL : Box := [(63668139768255964,66026219018932111),(208468943755088098,208690013684838987),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2018175583015405,-1950903063581558)]

def ruleR02RRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 8, 10, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR02RRRLLL : EfficientHigh.check ruleR02RRRLLL boxR02RRRLLL = true := by decide +kernel

theorem areaR02RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLL boxR02RRRLLL).symm.trans geometryR02RRRLLL) hit

def boxR02RRRLLR : Box := [(63668139768255964,66026219018932111),(208468943755088098,208690013684838987),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2018175583015405,-1950903063581558)]

def ruleR02RRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02RRRLLR : EfficientHigh.check ruleR02RRRLLR boxR02RRRLLR = true := by decide +kernel

theorem areaR02RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLR boxR02RRRLLR).symm.trans geometryR02RRRLLR) hit

theorem areaR02RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLL 2 hit with left | right
  · exact areaR02RRRLLL p w left
  · exact areaR02RRRLLR p w right

def boxR02RRRLR : Box := [(63668139768255964,66026219018932111),(208468943755088098,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1950903063581558,-1883630544147711)]

def boxR02RRRLRL : Box := [(63668139768255964,66026219018932111),(208468943755088098,208690013684838987),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1950903063581558,-1883630544147711)]

def ruleR02RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 8, 10, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR02RRRLRL : EfficientHigh.check ruleR02RRRLRL boxR02RRRLRL = true := by decide +kernel

theorem areaR02RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRL boxR02RRRLRL).symm.trans geometryR02RRRLRL) hit

def boxR02RRRLRR : Box := [(63668139768255964,66026219018932111),(208468943755088098,208690013684838987),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1950903063581558,-1883630544147711)]

def ruleR02RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02RRRLRR : EfficientHigh.check ruleR02RRRLRR boxR02RRRLRR = true := by decide +kernel

theorem areaR02RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRR boxR02RRRLRR).symm.trans geometryR02RRRLRR) hit

theorem areaR02RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLR 2 hit with left | right
  · exact areaR02RRRLRL p w left
  · exact areaR02RRRLRR p w right

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRL 8 hit with left | right
  · exact areaR02RRRLL p w left
  · exact areaR02RRRLR p w right

def boxR02RRRR : Box := [(63668139768255964,66026219018932111),(208468943755088098,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2018175583015405,-1883630544147711)]

def ruleR02RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRR : EfficientHigh.check ruleR02RRRR boxR02RRRR = true := by decide +kernel

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRR boxR02RRRR).symm.trans geometryR02RRRR) hit

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 4 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (369,2672,31,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 6, 12, 0, 9, 8]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (369,2672,32,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(207805733965835432,208247873825337209),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨14402832232437760,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32994457694353664,[11, 6, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7584519983563264,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨2455077581761792,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14620706545811456,[6, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(63668139768255964,66026219018932111),(208247873825337209,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (369,2678,18,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63078619955586927,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨22856718188755968,[3, 4, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨41296479811196928,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨7904396037975040,[0, 8, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (369,2707,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63373379861921445,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(18017991256084717,18187972305670422),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-9269507632013500,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (369,2708,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63373379861921445,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(18017991256084717,18187972305670422),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-9211815439922973,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 12]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (369,2708,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(62489100142917890,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨16202775719700224,[6, 0, 7, 8, 10, 3]⟩,.terminal⟩,⟨⟨25946842501407232,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨27932860834254592,[3, 6, 12, 0, 7, 8]⟩,.terminal⟩,⟨⟨1975114982565888,[4, 12, 0, 7, 2, 10, 3]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (369,2713,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(62489100142917890,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10307418731352351,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (369,2713,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63078619955586927),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,17946012249860289),(-6458161865649292,-6228893336395054),(9518938776799473,10230751613023816),(-8853731711534954,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1150719424533047)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (369,2720,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(62489100142917890,63078619955586927),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,17946012249860289),(-6458161865649292,-6228893336395054),(9518938776799473,10230751613023816),(-8853731711534954,-8610882487532389),(4079545190056917,5186549253870991),(-2152720621883098,-1076360310941549)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (369,2720,6,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9055657986731499,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9055657986731499,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨53371043158734592,[4, 12, 0, 2, 1, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18686550879193344,[4, 12, 0, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9055657986731499,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 11, 4, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (369,2785,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-8858286472054091,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (369,2785,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def boxR14L : Box := [(66026219018932111,75458536021636699),(206921454246831877,207805733965835432),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨29439234912890112,[0, 8, 1, 11, 6]⟩,.terminal⟩,⟨⟨34484106801291520,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨848720605091328,[0, 8, 11, 6, 12]⟩,.terminal⟩,⟨⟨7285531718654976,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(66026219018932111,75458536021636699),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def boxR14RL : Box := [(66026219018932111,75458536021636699),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨29439234912890112,[0, 8, 1, 11, 6]⟩,.terminal⟩,⟨⟨34484106801291520,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨848720605091328,[0, 8, 11, 6, 12]⟩,.terminal⟩,⟨⟨7285531718654976,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(66026219018932111,75458536021636699),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 1, 11, 3, 6, 12]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (369,2801,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨37020296689868800,[0, 8, 1, 11, 6]⟩,.terminal⟩,⟨⟨35037297348059136,[0, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (369,2801,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0369B003
