import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0113B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 12, 0, 9, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (113,850,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9936792658146088),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (113,850,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,64847179393594037),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16998104958570488,17338067057741898),(-8139974851495462,-8072702332061615),(6119317785085375,6799241983428195),(-10763603109415486,-10629058070547793),(2719696793371278,3399620991714097),(-2803234243003359,-2152720621883098)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (113,858,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9184107133287569,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (113,960,6,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9032869052041064,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-899232656733156)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (113,1083,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9461345844044735,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-59825096874049)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (113,1083,9,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10196950116236565,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨38223766415993600,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨19717210811057152,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨14116616810877184,[0, 5, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (113,1083,16,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9343809820105709,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-60971533195192)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (113,1084,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-10006770670020083,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨41172488789904896,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨30885105248023040,[1, 11, 4, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (113,1084,8,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9406478309640495,-8610882487532389),(2719696793371278,4079545190056917),(-3789730087268327,-2152720621883098)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (113,1084,9,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-10059890807768903,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨32540277354836480,[4, 0, 9, 5, 10, 1, 3]⟩,.terminal⟩,⟨⟨39517316683091456,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (113,1084,10,0) = some boxR10 := by native_decide

def boxR11 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84006573305337727),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨26622592904694016,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨45435001133233920,[0, 5, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(68384298269608258,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(68384298269608258,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,8839014578456653),(-10763603109415486,-10494513031680099),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(68384298269608258,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(14958332363542030,15638256561884849),(-8610882487532389,-7534522176590841),(8159090380113834,8839014578456653),(-10763603109415486,-10494513031680099),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨26622592904694016,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨45435001133233920,[0, 5, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(68384298269608258,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,8839014578456653),(-10763603109415486,-10494513031680099),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RLRL : Box := [(68384298269608258,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,8839014578456653),(-10763603109415486,-10494513031680099),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR11RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRL : EfficientHigh.check ruleR11RLRL boxR11RLRL = true := by decide +kernel

theorem areaR11RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRL boxR11RLRL).symm.trans geometryR11RLRL) hit

def boxR11RLRR : Box := [(68384298269608258,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,8839014578456653),(-10763603109415486,-10494513031680099),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RLRR : EfficientHigh.check ruleR11RLRR boxR11RLRR = true := by decide +kernel

theorem areaR11RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRR boxR11RLRR).symm.trans geometryR11RLRR) hit

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLR 7 hit with left | right
  · exact areaR11RLRL p w left
  · exact areaR11RLRR p w right

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(68384298269608258,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,8839014578456653),(-10494513031680099,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨26622592904694016,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨45435001133233920,[0, 5, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (113,1110,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LL : Box := [(66026219018932111,68384298269608258),(83122293586334172,84006573305337727),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨15276462440763392,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨43062881851558400,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨13718249745606144,[1, 3, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit

def boxR12LR : Box := [(66026219018932111,68384298269608258),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRL : Box := [(66026219018932111,68384298269608258),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRLL : Box := [(66026219018932111,68384298269608258),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRLLL : Box := [(66026219018932111,67205258644270184),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRLLLL : Box := [(66026219018932111,67205258644270184),(84006573305337727,84448713164839505),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12LRLLLL : FullHigh.Rule := .corner [⟨⟨15276462440763392,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨43062881851558400,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨13718249745606144,[1, 3, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLLLL : EfficientHigh.check ruleR12LRLLLL boxR12LRLLLL = true := by decide +kernel

theorem areaR12LRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLLL boxR12LRLLLL).symm.trans geometryR12LRLLLL) hit

def boxR12LRLLLR : Box := [(66026219018932111,67205258644270184),(84448713164839505,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRLLLRL : Box := [(66026219018932111,67205258644270184),(84448713164839505,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6996342021120067,-6727251943384680),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRLLLRLL : Box := [(66026219018932111,67205258644270184),(84448713164839505,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6996342021120067,-6727251943384680),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR12LRLLLRLL : FullHigh.Rule := .corner [⟨⟨67039588731961344,[1, 11, 7, 12, 0, 9, 5]⟩,.terminal⟩,⟨⟨5018005305966592,[1, 11, 7, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR12LRLLLRLL : EfficientHigh.check ruleR12LRLLLRLL boxR12LRLLLRLL = true := by decide +kernel

theorem areaR12LRLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLLRLL boxR12LRLLLRLL).symm.trans geometryR12LRLLLRLL) hit

def boxR12LRLLLRLR : Box := [(66026219018932111,67205258644270184),(84448713164839505,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6996342021120067,-6727251943384680),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR12LRLLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR12LRLLLRLR : EfficientHigh.check ruleR12LRLLLRLR boxR12LRLLLRLR = true := by decide +kernel

theorem areaR12LRLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLLRLR boxR12LRLLLRLR).symm.trans geometryR12LRLLLRLR) hit

theorem areaR12LRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLLLRL 7 hit with left | right
  · exact areaR12LRLLLRLL p w left
  · exact areaR12LRLLLRLR p w right

def boxR12LRLLLRR : Box := [(66026219018932111,67205258644270184),(84448713164839505,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6996342021120067,-6727251943384680),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12LRLLLRR : FullHigh.Rule := .corner [⟨⟨15276462440763392,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨43062881851558400,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨13718249745606144,[1, 3, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLLLRR : EfficientHigh.check ruleR12LRLLLRR boxR12LRLLLRR = true := by decide +kernel

theorem areaR12LRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLLRR boxR12LRLLLRR).symm.trans geometryR12LRLLLRR) hit

theorem areaR12LRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLLLR 5 hit with left | right
  · exact areaR12LRLLLRL p w left
  · exact areaR12LRLLLRR p w right

theorem areaR12LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLLL 1 hit with left | right
  · exact areaR12LRLLLL p w left
  · exact areaR12LRLLLR p w right

def boxR12LRLLR : Box := [(67205258644270184,68384298269608258),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12LRLLR : FullHigh.Rule := .corner [⟨⟨15276462440763392,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨43062881851558400,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨13718249745606144,[1, 3, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLLR : EfficientHigh.check ruleR12LRLLR boxR12LRLLR = true := by decide +kernel

theorem areaR12LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLR boxR12LRLLR).symm.trans geometryR12LRLLR) hit

theorem areaR12LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLL 0 hit with left | right
  · exact areaR12LRLLL p w left
  · exact areaR12LRLLR p w right

def boxR12LRLR : Box := [(66026219018932111,68384298269608258),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRLRL : Box := [(66026219018932111,67205258644270184),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRLRLL : Box := [(66026219018932111,67205258644270184),(84006573305337727,84448713164839505),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12LRLRLL : FullHigh.Rule := .corner [⟨⟨15276462440763392,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨43062881851558400,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨13718249745606144,[1, 3, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLRLL : EfficientHigh.check ruleR12LRLRLL boxR12LRLRLL = true := by decide +kernel

theorem areaR12LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRLL boxR12LRLRLL).symm.trans geometryR12LRLRLL) hit

def boxR12LRLRLR : Box := [(66026219018932111,67205258644270184),(84448713164839505,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRLRLRL : Box := [(66026219018932111,67205258644270184),(84448713164839505,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRLRLRLL : Box := [(66026219018932111,67205258644270184),(84448713164839505,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR12LRLRLRLL : FullHigh.Rule := .corner [⟨⟨8471367482040064,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨4592266525401600,[1, 11, 7, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨58993960030486272,[1, 11, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR12LRLRLRLL : EfficientHigh.check ruleR12LRLRLRLL boxR12LRLRLRLL = true := by decide +kernel

theorem areaR12LRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRLRLL boxR12LRLRLRLL).symm.trans geometryR12LRLRLRLL) hit

def boxR12LRLRLRLR : Box := [(66026219018932111,67205258644270184),(84448713164839505,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR12LRLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR12LRLRLRLR : EfficientHigh.check ruleR12LRLRLRLR boxR12LRLRLRLR = true := by decide +kernel

theorem areaR12LRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRLRLR boxR12LRLRLRLR).symm.trans geometryR12LRLRLRLR) hit

theorem areaR12LRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLRLRL 7 hit with left | right
  · exact areaR12LRLRLRLL p w left
  · exact areaR12LRLRLRLR p w right

def boxR12LRLRLRR : Box := [(66026219018932111,67205258644270184),(84448713164839505,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRLRLRRL : Box := [(66026219018932111,67205258644270184),(84448713164839505,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR12LRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LRLRLRRL : EfficientHigh.check ruleR12LRLRLRRL boxR12LRLRLRRL = true := by decide +kernel

theorem areaR12LRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRLRRL boxR12LRLRLRRL).symm.trans geometryR12LRLRLRRL) hit

def boxR12LRLRLRRR : Box := [(66026219018932111,67205258644270184),(84448713164839505,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR12LRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR12LRLRLRRR : EfficientHigh.check ruleR12LRLRLRRR boxR12LRLRLRRR = true := by decide +kernel

theorem areaR12LRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRLRRR boxR12LRLRLRRR).symm.trans geometryR12LRLRLRRR) hit

theorem areaR12LRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLRLRR 7 hit with left | right
  · exact areaR12LRLRLRRL p w left
  · exact areaR12LRLRLRRR p w right

theorem areaR12LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLRLR 5 hit with left | right
  · exact areaR12LRLRLRL p w left
  · exact areaR12LRLRLRR p w right

theorem areaR12LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLRL 1 hit with left | right
  · exact areaR12LRLRLL p w left
  · exact areaR12LRLRLR p w right

def boxR12LRLRR : Box := [(67205258644270184,68384298269608258),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12LRLRR : FullHigh.Rule := .corner [⟨⟨15276462440763392,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨43062881851558400,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨13718249745606144,[1, 3, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLRR : EfficientHigh.check ruleR12LRLRR boxR12LRLRR = true := by decide +kernel

theorem areaR12LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRR boxR12LRLRR).symm.trans geometryR12LRLRR) hit

theorem areaR12LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLR 0 hit with left | right
  · exact areaR12LRLRL p w left
  · exact areaR12LRLRR p w right

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRL 3 hit with left | right
  · exact areaR12LRLL p w left
  · exact areaR12LRLR p w right

def boxR12LRR : Box := [(66026219018932111,68384298269608258),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6996342021120067,-6727251943384680),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨15276462440763392,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨43062881851558400,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨13718249745606144,[1, 3, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨15276462440763392,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨43062881851558400,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨13718249745606144,[1, 3, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (113,1187,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(67205258644270184,68384298269608258),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-10763603109415486,-9903548166560750),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (113,1195,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR14LL : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit

def boxR14LR : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨14210632550090496,[1, 3, 7, 0, 8, 5]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2220612447640320,[5, 1, 3, 7, 4, 0]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨42036993549588992,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨13589355490608128,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨14210632550090496,[1, 3, 7, 0, 8, 5]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2220612447640320,[5, 1, 3, 7, 4, 0]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨42036993549588992,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨13589355490608128,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (113,1227,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨14085821280601600,[1, 3, 7, 0, 8, 5]⟩,.terminal⟩,⟨⟨43950315373556480,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨14021457383769856,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (113,1227,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0113B003
