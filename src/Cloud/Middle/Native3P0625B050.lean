import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B050
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (625,3128,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3128,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 3, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (625,3128,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3128,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (625,3128,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3128,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,3128,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (625,3128,3,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3128,3,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done (.branch (1,1) .done .done)) .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (2,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done) .done) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,3128,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,3128,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-17221764975064777,-15069044353181680),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,3161,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-15069044353181680),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 8, 1, 11, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,3161,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (625,3271,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3271,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (625,3271,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3271,1,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,3271,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,3271,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (625,3271,2,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3271,2,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 11, 3, 1, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 2 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (625,3271,3,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3271,3,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 1, 4, 12]⟩,(.cut 4 9 true (.side 11 true) (.cut 0 4 true (.side 11 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (625,3271,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3271,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (625,3271,5,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3271,5,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (625,3271,6,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3271,6,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (625,3271,7,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3271,7,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,3271,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RRL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR08RRL : native3View.lookup (625,3271,8,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3271,8,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR08RRR : native3View.lookup (625,3271,9,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3271,9,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,3271,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (2,1) .done .done)))) .done) .done))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,3288,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]

def boxR10L : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,3291,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (625,3291,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3291,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,3291,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (625,3293,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3293,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 3, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) .done (.branch (0,0) .done .done))

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (625,3293,1,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3293,1,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (625,3293,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3293,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,3293,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 1, 4, 12]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RLL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (625,3293,3,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3293,3,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RRL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)) .done)

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,3293,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (625,3293,4,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3293,4,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (625,3293,5,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3293,5,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (625,3293,6,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3293,6,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (625,3293,7,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3293,7,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 3, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (625,3293,8,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3293,8,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (625,3293,9,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3293,9,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,3293,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15L : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15LL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RLL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR15RLL : native3View.lookup (625,3293,10,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3293,10,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RRL : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (625,3293,11,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3293,11,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,3293,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B050
