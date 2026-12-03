import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0369B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(1699810495857048,2039772595028458),(-2152720621883098,-1614540466412324)]

def boxR00L : Box := [(58951981266903670,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(1699810495857048,1869791545442753),(-2152720621883098,-1614540466412324)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(58951981266903670,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(1869791545442753,2039772595028458),(-2152720621883098,-1614540466412324)]

def boxR00RL : Box := [(58951981266903670,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8745427526400083),(1869791545442753,2039772595028458),(-2152720621883098,-1614540466412324)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(58951981266903670,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8745427526400083,-8610882487532389),(1869791545442753,2039772595028458),(-2152720621883098,-1614540466412324)]

def boxR00RRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8745427526400083,-8610882487532389),(1869791545442753,2039772595028458),(-2152720621883098,-1883630544147711)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8745427526400083,-8610882487532389),(1869791545442753,2039772595028458),(-1883630544147711,-1614540466412324)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (369,491,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7733001216488611,-7534522176590841),(5439393586742556,6799241983428195),(-9149062643003164,-8879972565267777),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (369,492,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8350996686571436,-7534522176590841),(5439393586742556,6119317785085375),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨34397125630870016,[6, 12, 0, 7, 2, 3, 1]⟩,.terminal⟩,⟨⟨25450327094330112,[7, 8, 10, 1, 6, 12, 0]⟩,.terminal⟩,⟨⟨332384476652544,[0, 2, 3, 1, 6, 12]⟩,.terminal⟩,⟨⟨11877756836075264,[1, 6, 12, 0, 7, 2]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (369,498,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1479995427544631)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1479995427544631)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨12858969775410944,[8, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨53008654421444864,[12, 0, 7, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6189969841072128,[1, 6, 12, 0, 7, 8]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1479995427544631)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (369,507,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(60131020892241743,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16998104958570488,17338067057741898),(-6458161865649292,-5454160349488749),(8159090380113834,9518938776799473),(-9122979235113314,-8610882487532389),(1359848396685639,2719696793371278),(-3858689925338565,-2152720621883098)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (369,536,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9687242798473938,-9149062643003164),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (369,555,12,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (369,555,14,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (369,555,19,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨34954225268254976,[1, 6, 12, 0, 7, 8]⟩,.terminal⟩,⟨⟨37103368769672960,[1, 6, 0, 9, 8, 2]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (369,557,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,0) (.branch (0,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done) .done))

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (369,560,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(59541501079572706,60131020892241743),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(59541501079572706,60131020892241743),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2379734694199868,2549715743785573),(-2152720621883098,-1076360310941549)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨39908662684863232,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19196827902830080,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨10103660329368576,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨2848443120866048,[0, 2, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(59541501079572706,60131020892241743),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10RL : Box := [(59541501079572706,60131020892241743),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(59541501079572706,60131020892241743),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨39908662684863232,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19196827902830080,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨10103660329368576,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨2848443120866048,[0, 2, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (369,599,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(59541501079572706,60131020892241743),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(59541501079572706,59836260985907224),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨10543332950446336,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨11960388136493568,[0, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10378252434075392,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨34936543118547712,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4239077398364928,[2, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(59836260985907224,60131020892241743),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(59836260985907224,60131020892241743),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6727251943384680),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨10543332950446336,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨11960388136493568,[0, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10378252434075392,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨34936543118547712,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4239077398364928,[2, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(59836260985907224,60131020892241743),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11RRL : Box := [(59836260985907224,60131020892241743),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(2379734694199868,2549715743785573),(-2152720621883098,-1076360310941549)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨10543332950446336,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨11960388136493568,[0, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10378252434075392,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨34936543118547712,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4239077398364928,[2, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(59836260985907224,60131020892241743),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11RRRL : Box := [(59836260985907224,60131020892241743),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRL : EfficientHigh.check ruleR11RRRL boxR11RRRL = true := by decide +kernel

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRL boxR11RRRL).symm.trans geometryR11RRRL) hit

def boxR11RRRR : Box := [(59836260985907224,60131020892241743),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11RRRRL : Box := [(59836260985907224,60131020892241743),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RRRRL : EfficientHigh.check ruleR11RRRRL boxR11RRRRL = true := by decide +kernel

theorem areaR11RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRL boxR11RRRRL).symm.trans geometryR11RRRRL) hit

def boxR11RRRRR : Box := [(59836260985907224,60131020892241743),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6727251943384680,-6458161865649292),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RRRRR : FullHigh.Rule := .corner [⟨⟨10543332950446336,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨11960388136493568,[0, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10378252434075392,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨34936543118547712,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4239077398364928,[2, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,3) .done .done) .done)

theorem geometryR11RRRRR : EfficientHigh.check ruleR11RRRRR boxR11RRRRR = true := by decide +kernel

theorem areaR11RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRR boxR11RRRRR).symm.trans geometryR11RRRRR) hit

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRR 5 hit with left | right
  · exact areaR11RRRRL p w left
  · exact areaR11RRRRR p w right

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 3 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (369,727,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨38577011951514624,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨21134469449721856,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨12346112636691456,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩] (.branch (2,3) .done (.branch (1,3) .done (.branch (0,1) .done .done)))

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (369,928,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(206921454246831877,207805733965835432),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(679924198342819,1359848396685639),(-1076360310941549,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨47548180380697600,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨17955237168394752,[8, 1, 3, 6, 12, 0]⟩,.terminal⟩,⟨⟨6554176488835584,[0, 2, 1, 3, 6, 12]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (369,947,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,1768559438007110),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨11731532114656512,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨29866875494507776,[12, 0, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21412804390090752,[12, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5940021241422080,[12, 0, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨619509829456384,[2, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2486850967794432,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(1768559438007110,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(1768559438007110,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨11731532114656512,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨29866875494507776,[12, 0, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21412804390090752,[12, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5940021241422080,[12, 0, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨619509829456384,[2, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2486850967794432,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(1768559438007110,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(1768559438007110,2652839157010665),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨11731532114656512,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨29866875494507776,[12, 0, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21412804390090752,[12, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5940021241422080,[12, 0, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨619509829456384,[2, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2486850967794432,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit

def boxR14RRR : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(2652839157010665,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14RRRL : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(2652839157010665,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRL : EfficientHigh.check ruleR14RRRL boxR14RRRL = true := by decide +kernel

theorem areaR14RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRL boxR14RRRL).symm.trans geometryR14RRRL) hit

def boxR14RRRR : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(2652839157010665,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RRRR : FullHigh.Rule := .corner [⟨⟨11731532114656512,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨29866875494507776,[12, 0, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21412804390090752,[12, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5940021241422080,[12, 0, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨619509829456384,[2, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2486850967794432,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRR : EfficientHigh.check ruleR14RRRR boxR14RRRR = true := by decide +kernel

theorem areaR14RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRR boxR14RRRR).symm.trans geometryR14RRRR) hit

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRR 5 hit with left | right
  · exact areaR14RRRL p w left
  · exact areaR14RRRR p w right

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (369,1143,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR15L : Box := [(58951981266903670,60131020892241743),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 12, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(60131020892241743,61310060517579817),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 3, 4, 6, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (369,1177,11,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0369B001
