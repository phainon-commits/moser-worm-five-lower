import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0625B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5650891632443131),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5650891632443131),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(58951981266903670,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5650891632443131),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5650891632443131,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (625,2060,7,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(307729342213237151,308613621932240706),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(0,5439393586742556),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(0,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RLLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01RLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RLLLL : EfficientHigh.check ruleR01RLLLL boxR01RLLLL = true := by decide +kernel

theorem areaR01RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLL boxR01RLLLL).symm.trans geometryR01RLLLL) hit

def boxR01RLLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01RLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLLLR : EfficientHigh.check ruleR01RLLLR boxR01RLLLR = true := by decide +kernel

theorem areaR01RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLR boxR01RLLLR).symm.trans geometryR01RLLLR) hit

theorem areaR01RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLL 7 hit with left | right
  · exact areaR01RLLLL p w left
  · exact areaR01RLLLR p w right

def boxR01RLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RLLRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RLLRL : EfficientHigh.check ruleR01RLLRL boxR01RLLRL = true := by decide +kernel

theorem areaR01RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRL boxR01RLLRL).symm.trans geometryR01RLLRL) hit

def boxR01RLLRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR01RLLRR : EfficientHigh.check ruleR01RLLRR boxR01RLLRR = true := by decide +kernel

theorem areaR01RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRR boxR01RLLRR).symm.trans geometryR01RLLRR) hit

theorem areaR01RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLR 7 hit with left | right
  · exact areaR01RLLRL p w left
  · exact areaR01RLLRR p w right

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLL 5 hit with left | right
  · exact areaR01RLLL p w left
  · exact areaR01RLLR p w right

def boxR01RLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(0,5439393586742556),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (625,2072,8,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(307729342213237151,308613621932240706),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 3, 5, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (625,2072,15,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(1768559438007110,3537118876014220),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(5439393586742556,8159090380113834),(-16333877786512893,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (625,2334,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(1768559438007110,3537118876014220),(14274504895402169,16318180760227669),(-11116348811237176,-10763603109415486),(10878787173485113,12883002858663564),(-16073703034599848,-14323366429343347),(2719696793371278,5439393586742556),(-2152720621883098,-1086846132025947)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 8, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (625,2350,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(14509793116062334,16318180760227669),(-11737011132875345,-10763603109415486),(10878787173485113,12758560114336003),(-14820942130573750,-13357639745407931),(2719696793371278,5439393586742556),(-2152720621883098,-1155490357834299)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (625,2350,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-16059273501393753,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-16059273501393753,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(57772941641565597,58362461454234633),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-16059273501393753,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit

def boxR06LR : Box := [(58362461454234633,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-16059273501393753,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(58362461454234633,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-10494513031680099),(2719696793371278,5439393586742556),(-16059273501393753,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LRLL : Box := [(58362461454234633,58951981266903670),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-10494513031680099),(2719696793371278,5439393586742556),(-16059273501393753,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LRLLL : Box := [(58362461454234633,58951981266903670),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-10494513031680099),(2719696793371278,5439393586742556),(-16059273501393753,-14487798616346168),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LRLLL : EfficientHigh.check ruleR06LRLLL boxR06LRLLL = true := by decide +kernel

theorem areaR06LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLLL boxR06LRLLL).symm.trans geometryR06LRLLL) hit

def boxR06LRLLR : Box := [(58362461454234633,58951981266903670),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-10494513031680099),(2719696793371278,5439393586742556),(-14487798616346168,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LRLLR : EfficientHigh.check ruleR06LRLLR boxR06LRLLR = true := by decide +kernel

theorem areaR06LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLLR boxR06LRLLR).symm.trans geometryR06LRLLR) hit

theorem areaR06LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLL 6 hit with left | right
  · exact areaR06LRLLL p w left
  · exact areaR06LRLLR p w right

def boxR06LRLR : Box := [(58362461454234633,58951981266903670),(314803579965265592,318340698841279812),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-10494513031680099),(2719696793371278,5439393586742556),(-16059273501393753,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LRLR : EfficientHigh.check ruleR06LRLR boxR06LRLR = true := by decide +kernel

theorem areaR06LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLR boxR06LRLR).symm.trans geometryR06LRLR) hit

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRL 1 hit with left | right
  · exact areaR06LRLL p w left
  · exact areaR06LRLR p w right

def boxR06LRR : Box := [(58362461454234633,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,13598483966856391),(-10494513031680099,-10225422953944712),(2719696793371278,5439393586742556),(-16059273501393753,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (2,3) .done .done) .done))

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 0 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-16059273501393753,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (625,2366,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58362461454234633,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(58362461454234633,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(58362461454234633,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (2,3) .done .done) .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (625,2389,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9670599655978997,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10373125169051775),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (625,2458,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9828084410052650,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10060169670657829),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (625,2458,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (625,2458,8,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8159090380113834,8839014578456653),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8839014578456653,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8839014578456653,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8839014578456653,9518938776799473),(-13992684042240132,-13723593964504745),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,70742377520284405),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8839014578456653,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (625,2507,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8159090380113834,8839014578456653),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8839014578456653,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(311266461089251372,313035020527258482),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8839014578456653,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(70742377520284405,75458536021636699),(311266461089251372,313035020527258482),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8839014578456653,9518938776799473),(-13992684042240132,-13723593964504745),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit

def boxR12RLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,313035020527258482),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,313035020527258482),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRLL : Box := [(70742377520284405,75458536021636699),(311266461089251372,313035020527258482),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(8839014578456653,9178976677628063),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12RLRLL : EfficientHigh.check ruleR12RLRLL boxR12RLRLL = true := by decide +kernel

theorem areaR12RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRLL boxR12RLRLL).symm.trans geometryR12RLRLL) hit

def boxR12RLRLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,313035020527258482),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(9178976677628063,9518938776799473),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLRLR : FullHigh.Rule := .corner [⟨⟨46123195893288448,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨25934398144639488,[1, 5, 12, 0, 9, 2, 7]⟩,.terminal⟩] .done

theorem geometryR12RLRLR : EfficientHigh.check ruleR12RLRLR boxR12RLRLR = true := by decide +kernel

theorem areaR12RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRLR boxR12RLRLR).symm.trans geometryR12RLRLR) hit

theorem areaR12RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRL 5 hit with left | right
  · exact areaR12RLRLL p w left
  · exact areaR12RLRLR p w right

def boxR12RLRR : Box := [(70742377520284405,75458536021636699),(311266461089251372,313035020527258482),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,313035020527258482),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(8839014578456653,9178976677628063),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12RLRRL : EfficientHigh.check ruleR12RLRRL boxR12RLRRL = true := by decide +kernel

theorem areaR12RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRL boxR12RLRRL).symm.trans geometryR12RLRRL) hit

def boxR12RLRRR : Box := [(70742377520284405,75458536021636699),(311266461089251372,313035020527258482),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9178976677628063,9518938776799473),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9178976677628063,9518938776799473),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRLL : Box := [(70742377520284405,75458536021636699),(311266461089251372,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9178976677628063,9348957727213768),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRLLL : Box := [(70742377520284405,75458536021636699),(311266461089251372,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9178976677628063,9348957727213768),(-13723593964504745,-13454503886769358),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR12RLRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRRLLL : EfficientHigh.check ruleR12RLRRRLLL boxR12RLRRRLLL = true := by decide +kernel

theorem areaR12RLRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRLLL boxR12RLRRRLLL).symm.trans geometryR12RLRRRLLL) hit

def boxR12RLRRRLLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9178976677628063,9348957727213768),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRLLRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,311708600948753149),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9178976677628063,9348957727213768),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRLLRLL : Box := [(70742377520284405,75458536021636699),(311266461089251372,311708600948753149),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(9178976677628063,9348957727213768),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLRRRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRRLLRLL : EfficientHigh.check ruleR12RLRRRLLRLL boxR12RLRRRLLRLL = true := by decide +kernel

theorem areaR12RLRRRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRLLRLL boxR12RLRRRLLRLL).symm.trans geometryR12RLRRRLLRLL) hit

def boxR12RLRRRLLRLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,311708600948753149),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(9178976677628063,9348957727213768),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRLLRLRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,311708600948753149),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(9178976677628063,9348957727213768),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR12RLRRRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RLRRRLLRLRL : EfficientHigh.check ruleR12RLRRRLLRLRL boxR12RLRRRLLRLRL = true := by decide +kernel

theorem areaR12RLRRRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRLLRLRL boxR12RLRRRLLRLRL).symm.trans geometryR12RLRRRLLRLRL) hit

def boxR12RLRRRLLRLRR : Box := [(70742377520284405,75458536021636699),(311266461089251372,311708600948753149),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(9178976677628063,9348957727213768),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR12RLRRRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 3, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRRLLRLRR : EfficientHigh.check ruleR12RLRRRLLRLRR boxR12RLRRRLLRLRR = true := by decide +kernel

theorem areaR12RLRRRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRLLRLRR boxR12RLRRRLLRLRR).symm.trans geometryR12RLRRRLLRLRR) hit

theorem areaR12RLRRRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRLLRLR 8 hit with left | right
  · exact areaR12RLRRRLLRLRL p w left
  · exact areaR12RLRRRLLRLRR p w right

theorem areaR12RLRRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRLLRL 4 hit with left | right
  · exact areaR12RLRRRLLRLL p w left
  · exact areaR12RLRRRLLRLR p w right

def boxR12RLRRRLLRR : Box := [(70742377520284405,75458536021636699),(311708600948753149,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9178976677628063,9348957727213768),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLRRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12RLRRRLLRR : EfficientHigh.check ruleR12RLRRRLLRR boxR12RLRRRLLRR = true := by decide +kernel

theorem areaR12RLRRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRLLRR boxR12RLRRRLLRR).symm.trans geometryR12RLRRRLLRR) hit

theorem areaR12RLRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRLLR 1 hit with left | right
  · exact areaR12RLRRRLLRL p w left
  · exact areaR12RLRRRLLRR p w right

theorem areaR12RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRLL 7 hit with left | right
  · exact areaR12RLRRRLLL p w left
  · exact areaR12RLRRRLLR p w right

def boxR12RLRRRLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRLRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR12RLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRRLRL : EfficientHigh.check ruleR12RLRRRLRL boxR12RLRRRLRL = true := by decide +kernel

theorem areaR12RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRLRL boxR12RLRRRLRL).symm.trans geometryR12RLRRRLRL) hit

def boxR12RLRRRLRR : Box := [(70742377520284405,75458536021636699),(311266461089251372,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRLRRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,311708600948753149),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRLRRLL : Box := [(70742377520284405,75458536021636699),(311266461089251372,311708600948753149),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLRRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRRLRRLL : EfficientHigh.check ruleR12RLRRRLRRLL boxR12RLRRRLRRLL = true := by decide +kernel

theorem areaR12RLRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRLRRLL boxR12RLRRRLRRLL).symm.trans geometryR12RLRRRLRRLL) hit

def boxR12RLRRRLRRLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,311708600948753149),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRLRRLRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,311708600948753149),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR12RLRRRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RLRRRLRRLRL : EfficientHigh.check ruleR12RLRRRLRRLRL boxR12RLRRRLRRLRL = true := by decide +kernel

theorem areaR12RLRRRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRLRRLRL boxR12RLRRRLRRLRL).symm.trans geometryR12RLRRRLRRLRL) hit

def boxR12RLRRRLRRLRR : Box := [(70742377520284405,75458536021636699),(311266461089251372,311708600948753149),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR12RLRRRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 3, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRRLRRLRR : EfficientHigh.check ruleR12RLRRRLRRLRR boxR12RLRRRLRRLRR = true := by decide +kernel

theorem areaR12RLRRRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRLRRLRR boxR12RLRRRLRRLRR).symm.trans geometryR12RLRRRLRRLRR) hit

theorem areaR12RLRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRLRRLR 8 hit with left | right
  · exact areaR12RLRRRLRRLRL p w left
  · exact areaR12RLRRRLRRLRR p w right

theorem areaR12RLRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRLRRL 4 hit with left | right
  · exact areaR12RLRRRLRRLL p w left
  · exact areaR12RLRRRLRRLR p w right

def boxR12RLRRRLRRR : Box := [(70742377520284405,75458536021636699),(311708600948753149,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRLRRRL : Box := [(70742377520284405,75458536021636699),(311708600948753149,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLRRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRRLRRRL : EfficientHigh.check ruleR12RLRRRLRRRL boxR12RLRRRLRRRL = true := by decide +kernel

theorem areaR12RLRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRLRRRL boxR12RLRRRLRRRL).symm.trans geometryR12RLRRRLRRRL) hit

def boxR12RLRRRLRRRR : Box := [(70742377520284405,75458536021636699),(311708600948753149,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRLRRRRL : Box := [(70742377520284405,75458536021636699),(311708600948753149,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR12RLRRRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RLRRRLRRRRL : EfficientHigh.check ruleR12RLRRRLRRRRL boxR12RLRRRLRRRRL = true := by decide +kernel

theorem areaR12RLRRRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRLRRRRL boxR12RLRRRLRRRRL).symm.trans geometryR12RLRRRLRRRRL) hit

def boxR12RLRRRLRRRRR : Box := [(70742377520284405,75458536021636699),(311708600948753149,312150740808254927),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR12RLRRRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRRLRRRRR : EfficientHigh.check ruleR12RLRRRLRRRRR boxR12RLRRRLRRRRR = true := by decide +kernel

theorem areaR12RLRRRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRLRRRRR boxR12RLRRRLRRRRR).symm.trans geometryR12RLRRRLRRRRR) hit

theorem areaR12RLRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRLRRRR 8 hit with left | right
  · exact areaR12RLRRRLRRRRL p w left
  · exact areaR12RLRRRLRRRRR p w right

theorem areaR12RLRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRLRRR 4 hit with left | right
  · exact areaR12RLRRRLRRRL p w left
  · exact areaR12RLRRRLRRRR p w right

theorem areaR12RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRLRR 1 hit with left | right
  · exact areaR12RLRRRLRRL p w left
  · exact areaR12RLRRRLRRR p w right

theorem areaR12RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRLR 7 hit with left | right
  · exact areaR12RLRRRLRL p w left
  · exact areaR12RLRRRLRR p w right

theorem areaR12RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRL 5 hit with left | right
  · exact areaR12RLRRRLL p w left
  · exact areaR12RLRRRLR p w right

def boxR12RLRRRR : Box := [(70742377520284405,75458536021636699),(312150740808254927,313035020527258482),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9178976677628063,9518938776799473),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRRL : Box := [(70742377520284405,75458536021636699),(312150740808254927,313035020527258482),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9178976677628063,9348957727213768),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12RLRRRRL : EfficientHigh.check ruleR12RLRRRRL boxR12RLRRRRL = true := by decide +kernel

theorem areaR12RLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRRL boxR12RLRRRRL).symm.trans geometryR12RLRRRRL) hit

def boxR12RLRRRRR : Box := [(70742377520284405,75458536021636699),(312150740808254927,313035020527258482),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRRRL : Box := [(70742377520284405,75458536021636699),(312150740808254927,313035020527258482),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR12RLRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRRRRL : EfficientHigh.check ruleR12RLRRRRRL boxR12RLRRRRRL = true := by decide +kernel

theorem areaR12RLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRRRL boxR12RLRRRRRL).symm.trans geometryR12RLRRRRRL) hit

def boxR12RLRRRRRR : Box := [(70742377520284405,75458536021636699),(312150740808254927,313035020527258482),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRRRRL : Box := [(70742377520284405,75458536021636699),(312150740808254927,312592880667756704),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLRRRRRRLL : Box := [(70742377520284405,75458536021636699),(312150740808254927,312592880667756704),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLRRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRRRRRLL : EfficientHigh.check ruleR12RLRRRRRRLL boxR12RLRRRRRRLL = true := by decide +kernel

theorem areaR12RLRRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRRRRLL boxR12RLRRRRRRLL).symm.trans geometryR12RLRRRRRRLL) hit

def boxR12RLRRRRRRLR : Box := [(70742377520284405,75458536021636699),(312150740808254927,312592880667756704),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLRRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RLRRRRRRLR : EfficientHigh.check ruleR12RLRRRRRRLR boxR12RLRRRRRRLR = true := by decide +kernel

theorem areaR12RLRRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRRRRLR boxR12RLRRRRRRLR).symm.trans geometryR12RLRRRRRRLR) hit

theorem areaR12RLRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRRRRL 4 hit with left | right
  · exact areaR12RLRRRRRRLL p w left
  · exact areaR12RLRRRRRRLR p w right

def boxR12RLRRRRRRR : Box := [(70742377520284405,75458536021636699),(312592880667756704,313035020527258482),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(9348957727213768,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLRRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12RLRRRRRRR : EfficientHigh.check ruleR12RLRRRRRRR boxR12RLRRRRRRR = true := by decide +kernel

theorem areaR12RLRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRRRRRR boxR12RLRRRRRRR).symm.trans geometryR12RLRRRRRRR) hit

theorem areaR12RLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRRRR 1 hit with left | right
  · exact areaR12RLRRRRRRL p w left
  · exact areaR12RLRRRRRRR p w right

theorem areaR12RLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRRR 7 hit with left | right
  · exact areaR12RLRRRRRL p w left
  · exact areaR12RLRRRRRR p w right

theorem areaR12RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRRR 5 hit with left | right
  · exact areaR12RLRRRRL p w left
  · exact areaR12RLRRRRR p w right

theorem areaR12RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRR 1 hit with left | right
  · exact areaR12RLRRRL p w left
  · exact areaR12RLRRRR p w right

theorem areaR12RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRR 5 hit with left | right
  · exact areaR12RLRRL p w left
  · exact areaR12RLRRR p w right

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLR 3 hit with left | right
  · exact areaR12RLRL p w left
  · exact areaR12RLRR p w right

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,75458536021636699),(313035020527258482,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8839014578456653,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (625,2507,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-10512942842219209,-8610882487532389),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-10512942842219209,-8610882487532389),(8159090380113834,8839014578456653),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-10512942842219209,-8610882487532389),(8839014578456653,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(0,3537118876014220),(10878787173485113,13598483966856391),(-10512942842219209,-8610882487532389),(8839014578456653,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,0) .done (.branch (2,3) .done .done)))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(66026219018932111,70742377520284405),(313035020527258482,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-10512942842219209,-8610882487532389),(8839014578456653,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (625,2507,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10005148653578289,-8610882487532389),(8839014578456653,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨18551270048387072,[6, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨17217102627354112,[1, 5, 0, 9, 6, 7]⟩,.terminal⟩,⟨⟨4878735204255488,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨31410486157931264,[10, 11, 5, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (625,2517,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-9149062643003164,-8610882487532389),(12238635570170752,12578597669342161),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(316572139403272702,317456419122276257),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-9149062643003164,-8610882487532389),(12238635570170752,12578597669342161),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨42878788146856960,[0, 2, 7, 8, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15309184717869568,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13869621173201408,[5, 0, 6, 2, 8, 3]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(66026219018932111,70742377520284405),(317456419122276257,318340698841279812),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-9149062643003164,-8610882487532389),(12238635570170752,12578597669342161),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨41448914149601536,[0, 2, 3, 5, 12]⟩,.terminal⟩,⟨⟨30608679888326400,[0, 9, 2, 3, 5]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (625,2617,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0625B002
