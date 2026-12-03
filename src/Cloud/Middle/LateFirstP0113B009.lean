import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0113B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (113,4434,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(64847179393594037,66026219018932111),(90196531338362613,91965090776369723),(7074237752028440,7958517471031995),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2421810699618486,-2152720621883098)]

def boxR01L : Box := [(64847179393594037,66026219018932111),(90196531338362613,91965090776369723),(7074237752028440,7958517471031995),(16998104958570488,17338067057741898),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2421810699618486,-2152720621883098)]

def boxR01LL : Box := [(64847179393594037,66026219018932111),(90196531338362613,91965090776369723),(7074237752028440,7958517471031995),(16998104958570488,17338067057741898),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2421810699618486,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit

def boxR01LR : Box := [(64847179393594037,66026219018932111),(90196531338362613,91965090776369723),(7074237752028440,7958517471031995),(16998104958570488,17338067057741898),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2421810699618486,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(64847179393594037,66026219018932111),(90196531338362613,91965090776369723),(7074237752028440,7958517471031995),(17338067057741898,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2421810699618486,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (113,4582,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(88427971900355503,89312251619359058),(7074237752028440,8842797190035550),(17678029156913308,17848010206499012),(-8610882487532389,-8072702332061615),(9518938776799473,10198862975142293),(-12916323731298583,-11839963420357035),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(88427971900355503,89312251619359058),(7074237752028440,8842797190035550),(17678029156913308,17848010206499012),(-8610882487532389,-8072702332061615),(9518938776799473,10198862975142293),(-12916323731298583,-11839963420357035),(4079545190056917,4759469388399736),(-2690900777353873,-2421810699618486)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨11337692777189888,[3, 7, 0, 9, 8, 5]⟩,.terminal⟩,⟨⟨27664001101844736,[0, 8, 5, 3, 7]⟩,.terminal⟩,⟨⟨21449681839620608,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨11606218319272704,[7, 0, 9, 8, 5, 10, 3]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(68384298269608258,70742377520284405),(88427971900355503,89312251619359058),(7074237752028440,8842797190035550),(17678029156913308,17848010206499012),(-8610882487532389,-8072702332061615),(9518938776799473,10198862975142293),(-12916323731298583,-11839963420357035),(4079545190056917,4759469388399736),(-2421810699618486,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 11, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) .done (.branch (0,1) .done (.branch (2,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (113,4734,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(91965090776369723,92849370495373278),(7074237752028440,10611356628042660),(16318180760227669,16658142859399078),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11640114565596602),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 11, 3, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (113,4907,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4580154335852331),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨5251150396733696,[0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨17184649962716416,[4, 0, 9, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨27331143435115776,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨22290650243362048,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (113,5273,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7421704483909418,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6848821391149977),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 11, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (113,5325,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7460280516877623,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6672013672659113),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7460280516877623,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6672013672659113),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7460280516877623,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6672013672659113),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06RL : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7460280516877623,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6672013672659113),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7460280516877623,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6672013672659113),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06RRL : Box := [(63668139768255964,64847179393594037),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7460280516877623,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6672013672659113),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(64847179393594037,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7460280516877623,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6672013672659113),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06RRRL : Box := [(64847179393594037,66026219018932111),(91965090776369723,95502209652383943),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7460280516877623,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6672013672659113),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(64847179393594037,66026219018932111),(95502209652383943,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7460280516877623,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6672013672659113),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 11, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 1 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (113,5325,8,0) = some boxR06 := by native_decide

def boxR07 : Box := [(64847179393594037,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 12, 0, 9, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (113,5370,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨25205479838830848,[7, 0, 9, 8, 5, 10, 1, 11]⟩,.terminal⟩,⟨⟨18803547353519104,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨14398913560377600,[3, 7, 12, 0, 9, 5]⟩,.terminal⟩,⟨⟨13649653285200384,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (113,5414,9,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(95502209652383943,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨31142765823785472,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨24076435842547456,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨8131220381726976,[1, 11, 7, 12, 0, 8, 2]⟩,.terminal⟩,⟨⟨8707171989868032,[7, 0, 9, 2, 5, 1, 3]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (113,5456,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10062249252821764,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 3, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (113,5473,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-11828082564252061,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨59461781537096960,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨12595812500830976,[8, 5, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (113,5494,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-11862357479432142,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨59461781537096960,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨12595812500830976,[8, 5, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (113,5505,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-11057041087888319,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (113,5505,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(65436699206263074,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14L : Box := [(65436699206263074,65731459112597592),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14LL : Box := [(65436699206263074,65731459112597592),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14LLL : Box := [(65436699206263074,65731459112597592),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,16658142859399078),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit

def boxR14LLR : Box := [(65436699206263074,65731459112597592),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16658142859399078,16998104958570488),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 11, 7, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(65436699206263074,65731459112597592),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16998104958570488,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14LRL : Box := [(65436699206263074,65731459112597592),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16998104958570488,17338067057741898),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 11, 7, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit

def boxR14LRR : Box := [(65436699206263074,65731459112597592),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(17338067057741898,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨52051799915017472,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14801482326149376,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨5204311796761088,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14RL : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14RLL : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,16658142859399078),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14RLLL : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,16658142859399078),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14RLLLL : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,16658142859399078),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1076360310941549,-941815272073856)]

def ruleR14RLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7, 4, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR14RLLLL : EfficientHigh.check ruleR14RLLLL boxR14RLLLL = true := by decide +kernel

theorem areaR14RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLLLL boxR14RLLLL).symm.trans geometryR14RLLLL) hit

def boxR14RLLLR : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,16658142859399078),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1076360310941549,-941815272073856)]

def ruleR14RLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLLLR : EfficientHigh.check ruleR14RLLLR boxR14RLLLR = true := by decide +kernel

theorem areaR14RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLLLR boxR14RLLLR).symm.trans geometryR14RLLLR) hit

theorem areaR14RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLLL 7 hit with left | right
  · exact areaR14RLLLL p w left
  · exact areaR14RLLLR p w right

def boxR14RLLR : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,16658142859399078),(-6458161865649292,-5381801554707744),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def ruleR14RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14RLLR : EfficientHigh.check ruleR14RLLR boxR14RLLR = true := by decide +kernel

theorem areaR14RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLLR boxR14RLLR).symm.trans geometryR14RLLR) hit

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLL 5 hit with left | right
  · exact areaR14RLLL p w left
  · exact areaR14RLLR p w right

def boxR14RLR : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16658142859399078,16998104958570488),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 11, 7, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16998104958570488,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14RRL : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16998104958570488,17338067057741898),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14RRLL : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16998104958570488,17338067057741898),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14RRLLL : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,7958517471031995),(16998104958570488,17338067057741898),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14RRLLLL : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,7958517471031995),(16998104958570488,17338067057741898),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1076360310941549,-941815272073856)]

def ruleR14RRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR14RRLLLL : EfficientHigh.check ruleR14RRLLLL boxR14RRLLLL = true := by decide +kernel

theorem areaR14RRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLLL boxR14RRLLLL).symm.trans geometryR14RRLLLL) hit

def boxR14RRLLLR : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,7958517471031995),(16998104958570488,17338067057741898),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1076360310941549,-941815272073856)]

def ruleR14RRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR14RRLLLR : EfficientHigh.check ruleR14RRLLLR boxR14RRLLLR = true := by decide +kernel

theorem areaR14RRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLLR boxR14RRLLLR).symm.trans geometryR14RRLLLR) hit

theorem areaR14RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLL 7 hit with left | right
  · exact areaR14RRLLLL p w left
  · exact areaR14RRLLLR p w right

def boxR14RRLLR : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7958517471031995,8842797190035550),(16998104958570488,17338067057741898),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def ruleR14RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7, 4, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR14RRLLR : EfficientHigh.check ruleR14RRLLR boxR14RRLLR = true := by decide +kernel

theorem areaR14RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLR boxR14RRLLR).symm.trans geometryR14RRLLR) hit

theorem areaR14RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLL 2 hit with left | right
  · exact areaR14RRLLL p w left
  · exact areaR14RRLLR p w right

def boxR14RRLR : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16998104958570488,17338067057741898),(-6458161865649292,-5381801554707744),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def ruleR14RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7, 4, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR14RRLR : EfficientHigh.check ruleR14RRLR boxR14RRLR = true := by decide +kernel

theorem areaR14RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLR boxR14RRLR).symm.trans geometryR14RRLR) hit

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRL 5 hit with left | right
  · exact areaR14RRLL p w left
  · exact areaR14RRLR p w right

def boxR14RRR : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(17338067057741898,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def boxR14RRRL : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(17338067057741898,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def ruleR14RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRRL : EfficientHigh.check ruleR14RRRL boxR14RRRL = true := by decide +kernel

theorem areaR14RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRL boxR14RRRL).symm.trans geometryR14RRRL) hit

def boxR14RRRR : Box := [(65731459112597592,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(17338067057741898,17678029156913308),(-6458161865649292,-5381801554707744),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]

def ruleR14RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 11, 7, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (113,5513,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10194706963334164,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10194706963334164,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR15LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10194706963334164,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]

def boxR15LLL : Box := [(63668139768255964,64847179393594037),(84890853024341283,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10194706963334164,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨53201350577998592,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨18856243459929344,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit

def boxR15LLR : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10194706963334164,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 0 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10194706963334164,-8610882487532389),(2719696793371278,4079545190056917),(-807270233206162,-538180155470775)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨53201350577998592,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨18856243459929344,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10194706963334164,-8610882487532389),(2719696793371278,4079545190056917),(-538180155470775,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨53201350577998592,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨18856243459929344,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (113,5515,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0113B009
