import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0113B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(71921417145622478,73100456770960552),(83122293586334172,83564433445835949),(7074237752028440,10611356628042660),(16318180760227669,18181658596762823),(-10494513031680099,-10225422953944712),(8159090380113834,9518938776799473),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4023317028133257,-2152720621883098)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 11, 7]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (113,280,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(4079545190056917,4759469388399736),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨39159934915957760,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨15957650480605696,[0, 5, 1, 7]⟩,.terminal⟩,⟨⟨14152959401336832,[0, 2, 1, 7]⟩,.terminal⟩,⟨⟨2787049240027648,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(4759469388399736,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9418152720738551),(4759469388399736,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨39159934915957760,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨15957650480605696,[0, 5, 1, 7]⟩,.terminal⟩,⟨⟨14152959401336832,[0, 2, 1, 7]⟩,.terminal⟩,⟨⟨2787049240027648,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9418152720738551,-9149062643003164),(4759469388399736,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (113,313,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(4079545190056917,4759469388399736),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨39159934915957760,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨15957650480605696,[0, 5, 1, 7]⟩,.terminal⟩,⟨⟨14152959401336832,[0, 2, 1, 7]⟩,.terminal⟩,⟨⟨2787049240027648,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(4759469388399736,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9418152720738551),(4759469388399736,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨39159934915957760,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨15957650480605696,[0, 5, 1, 7]⟩,.terminal⟩,⟨⟨14152959401336832,[0, 2, 1, 7]⟩,.terminal⟩,⟨⟨2787049240027648,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9418152720738551,-9149062643003164),(4759469388399736,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (113,313,7,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(4079545190056917,4759469388399736),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨30972758203042048,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨12952208596282112,[0, 2, 1, 7]⟩,.terminal⟩,⟨⟨9447517900400640,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨18685109338203136,[5, 1, 11, 7, 4, 0, 9]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (113,314,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR04LL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit

def boxR04LR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 11, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (113,326,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7938157293193922),(8159090380113834,9518938776799473),(-12109053498092422,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(64847179393594037,65436699206263074),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7938157293193922),(8159090380113834,9518938776799473),(-12109053498092422,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨62871847170866688,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨9185746867061248,[0, 5, 3, 7, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(65436699206263074,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7938157293193922),(8159090380113834,9518938776799473),(-12109053498092422,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR05RL : Box := [(65436699206263074,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7938157293193922),(8159090380113834,9518938776799473),(-12109053498092422,-11974508459224729),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨62871847170866688,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨9185746867061248,[0, 5, 3, 7, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(65436699206263074,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7938157293193922),(8159090380113834,9518938776799473),(-11974508459224729,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 1, 7, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (113,361,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨47645052502337792,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨24412541535590144,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,1) (.branch (0,3) .done (.branch (2,1) .done .done)) .done) .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (113,378,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨47645052502337792,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨24412541535590144,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11839963420357035,-11570873342621648),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨47645052502337792,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨24412541535590144,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11570873342621648,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11570873342621648,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨47645052502337792,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨24412541535590144,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5099431487571146,5439393586742556),(-11570873342621648,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (113,378,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨47645052502337792,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨24412541535590144,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (113,378,10,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨47645052502337792,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨24412541535590144,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11839963420357035,-11570873342621648),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨47645052502337792,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨24412541535590144,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11570873342621648,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11570873342621648,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨47645052502337792,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨24412541535590144,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5099431487571146,5439393586742556),(-11570873342621648,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (113,378,11,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,-438666456376574)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨46763049965709824,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨25294544072218112,[4, 0, 2, 5, 1, 11]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (113,378,19,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4419507289228326,4759469388399736),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-3107569491422548,-2152720621883098)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (113,380,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-11032693187150874),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11032693187150874,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4419507289228326),(-11032693187150874,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4419507289228326,4759469388399736),(-11032693187150874,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4419507289228326,4589488338814031),(-11032693187150874,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4589488338814031,4759469388399736),(-11032693187150874,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RRRL : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4589488338814031,4759469388399736),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR12RRRLL : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4589488338814031,4759469388399736),(-11032693187150874,-10898148148283180),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR12RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12RRRLL : EfficientHigh.check ruleR12RRRLL boxR12RRRLL = true := by decide +kernel

theorem areaR12RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLL boxR12RRRLL).symm.trans geometryR12RRRLL) hit

def boxR12RRRLR : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4589488338814031,4759469388399736),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR12RRRLRL : Box := [(61310060517579817,66026219018932111),(84006573305337727,84448713164839505),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4589488338814031,4759469388399736),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR12RRRLRLL : Box := [(61310060517579817,66026219018932111),(84006573305337727,84448713164839505),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4589488338814031,4759469388399736),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR12RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRLRLL : EfficientHigh.check ruleR12RRRLRLL boxR12RRRLRLL = true := by decide +kernel

theorem areaR12RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRLL boxR12RRRLRLL).symm.trans geometryR12RRRLRLL) hit

def boxR12RRRLRLR : Box := [(61310060517579817,66026219018932111),(84006573305337727,84448713164839505),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4589488338814031,4759469388399736),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR12RRRLRLRL : Box := [(61310060517579817,63668139768255964),(84006573305337727,84448713164839505),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4589488338814031,4759469388399736),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR12RRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRLRLRL : EfficientHigh.check ruleR12RRRLRLRL boxR12RRRLRLRL = true := by decide +kernel

theorem areaR12RRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRLRL boxR12RRRLRLRL).symm.trans geometryR12RRRLRLRL) hit

def boxR12RRRLRLRR : Box := [(63668139768255964,66026219018932111),(84006573305337727,84448713164839505),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4589488338814031,4759469388399736),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR12RRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRLRLRR : EfficientHigh.check ruleR12RRRLRLRR boxR12RRRLRLRR = true := by decide +kernel

theorem areaR12RRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRLRR boxR12RRRLRLRR).symm.trans geometryR12RRRLRLRR) hit

theorem areaR12RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLRLR 0 hit with left | right
  · exact areaR12RRRLRLRL p w left
  · exact areaR12RRRLRLRR p w right

theorem areaR12RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLRL 8 hit with left | right
  · exact areaR12RRRLRLL p w left
  · exact areaR12RRRLRLR p w right

def boxR12RRRLRR : Box := [(61310060517579817,66026219018932111),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4589488338814031,4759469388399736),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR12RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12RRRLRR : EfficientHigh.check ruleR12RRRLRR boxR12RRRLRR = true := by decide +kernel

theorem areaR12RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRR boxR12RRRLRR).symm.trans geometryR12RRRLRR) hit

theorem areaR12RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLR 1 hit with left | right
  · exact areaR12RRRLRL p w left
  · exact areaR12RRRLRR p w right

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRL 6 hit with left | right
  · exact areaR12RRRLL p w left
  · exact areaR12RRRLR p w right

def boxR12RRRR : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4589488338814031,4759469388399736),(-11032693187150874,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRR : EfficientHigh.check ruleR12RRRR boxR12RRRR = true := by decide +kernel

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRR boxR12RRRR).symm.trans geometryR12RRRR) hit

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 7 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (113,380,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-11032693187150874),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11032693187150874,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (113,380,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12331864586056949,13598483966856391),(-8282580162760245,-7534522176590841),(5099431487571146,5439393586742556),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (113,382,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5099431487571146,5439393586742556),(-11570873342621648,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5099431487571146,5439393586742556),(-11570873342621648,-11436328303753955),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15LL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5099431487571146,5269412537156851),(-11570873342621648,-11436328303753955),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨46963046366070016,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨25094547671857920,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit

def boxR15LR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5269412537156851,5439393586742556),(-11570873342621648,-11436328303753955),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5099431487571146,5439393586742556),(-11436328303753955,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5099431487571146,5269412537156851),(-11436328303753955,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RLL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5099431487571146,5184422012363998),(-11436328303753955,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit

def boxR15RLR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5184422012363998,5269412537156851),(-11436328303753955,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RLRL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5184422012363998,5269412537156851),(-11436328303753955,-11301783264886261),(1359848396685639,2039772595028458),(-3229080932824647,-2152720621883098)]

def ruleR15RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRL : EfficientHigh.check ruleR15RLRL boxR15RLRL = true := by decide +kernel

theorem areaR15RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRL boxR15RLRL).symm.trans geometryR15RLRL) hit

def boxR15RLRR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5184422012363998,5269412537156851),(-11436328303753955,-11301783264886261),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RLRRL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5184422012363998,5269412537156851),(-11436328303753955,-11369055784320108),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15RLRRL : EfficientHigh.check ruleR15RLRRL boxR15RLRRL = true := by decide +kernel

theorem areaR15RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRL boxR15RLRRL).symm.trans geometryR15RLRRL) hit

def boxR15RLRRR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5184422012363998,5269412537156851),(-11369055784320108,-11301783264886261),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RLRRRL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84006573305337727),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5184422012363998,5269412537156851),(-11369055784320108,-11301783264886261),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRRRL : EfficientHigh.check ruleR15RLRRRL boxR15RLRRRL = true := by decide +kernel

theorem areaR15RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRRL boxR15RLRRRL).symm.trans geometryR15RLRRRL) hit

def boxR15RLRRRR : Box := [(68384298269608258,70742377520284405),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5184422012363998,5269412537156851),(-11369055784320108,-11301783264886261),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15RLRRRR : EfficientHigh.check ruleR15RLRRRR boxR15RLRRRR = true := by decide +kernel

theorem areaR15RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRRR boxR15RLRRRR).symm.trans geometryR15RLRRRR) hit

theorem areaR15RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRR 1 hit with left | right
  · exact areaR15RLRRRL p w left
  · exact areaR15RLRRRR p w right

theorem areaR15RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRR 6 hit with left | right
  · exact areaR15RLRRL p w left
  · exact areaR15RLRRR p w right

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLR 7 hit with left | right
  · exact areaR15RLRL p w left
  · exact areaR15RLRR p w right

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(5269412537156851,5439393586742556),(-11436328303753955,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (113,442,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0113B001
