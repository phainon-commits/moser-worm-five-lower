import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0816B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (816,2239,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2239,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LLR : native3View.lookup (816,2239,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2239,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (816,2239,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2239,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (816,2239,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (816,2239,3,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2239,3,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (816,2239,4,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2239,4,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (816,2239,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨15007550788712448,[7, 10, 1, 8, 5, 4, 12, 0, 9, 2]⟩,(.cut 4 9 true (.side 4 true) (.cut 2 4 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17639048162578432,[10, 1, 8, 12, 0, 9, 6, 2, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨25612483239332864,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨5743949359308032,[2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨8054562487996160,[2, 7, 10, 1, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR02LRL : native3View.lookup (816,2246,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2246,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨15007550788712448,[7, 10, 1, 8, 5, 4, 12, 0, 9, 2]⟩,(.cut 4 9 true (.side 4 true) (.cut 2 4 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17639048162578432,[10, 1, 8, 12, 0, 9, 6, 2, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨25612483239332864,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨5743949359308032,[2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨8054562487996160,[2, 7, 10, 1, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨15007550788712448,[7, 10, 1, 8, 5, 4, 12, 0, 9, 2]⟩,(.cut 4 9 true (.side 4 true) (.cut 2 4 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17639048162578432,[10, 1, 8, 12, 0, 9, 6, 2, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨25612483239332864,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨5743949359308032,[2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨8054562487996160,[2, 7, 10, 1, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (816,2246,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR03LRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR03LRL : native3View.lookup (816,2248,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2248,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨545739800428544,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨34943223573103872,[10, 1, 8, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨720848363200512,[7, 1, 3, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29677193507286016,[10, 1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3947805004833280,[2, 7, 10, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2222783789075712,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR03RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR03RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR03RLL : native3View.lookup (816,2248,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2248,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨545739800428544,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨34943223573103872,[10, 1, 8, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨720848363200512,[7, 1, 3, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29677193507286016,[10, 1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3947805004833280,[2, 7, 10, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2222783789075712,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR03RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR03RRL : native3View.lookup (816,2248,3,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2248,3,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨545739800428544,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨34943223573103872,[10, 1, 8, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨720848363200512,[7, 1, 3, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29677193507286016,[10, 1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3947805004833280,[2, 7, 10, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2222783789075712,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (816,2248,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨545739800428544,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨34943223573103872,[10, 1, 8, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨720848363200512,[7, 1, 3, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29677193507286016,[10, 1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3947805004833280,[2, 7, 10, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2222783789075712,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR04RLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨545739800428544,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨34943223573103872,[10, 1, 8, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨720848363200512,[7, 1, 3, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29677193507286016,[10, 1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3947805004833280,[2, 7, 10, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2222783789075712,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(70742377520284405,73100456770960552),(351943328163414903,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 12]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨545739800428544,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨34943223573103872,[10, 1, 8, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨720848363200512,[7, 1, 3, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29677193507286016,[10, 1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3947805004833280,[2, 7, 10, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2222783789075712,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (816,2248,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-12916323731298583,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR05RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,1768559438007110),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(1768559438007110,3537118876014220),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (816,2260,0,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2260,0,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (816,2260,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (816,2260,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR07RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (816,2260,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2260,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (816,2260,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (816,2267,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2267,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (816,2267,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2267,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (816,2267,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2267,2,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (816,2267,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(0,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨23949780944613888,[7, 10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20166605784762624,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9563828357247232,[2, 7, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11005092347026176,[2, 7, 10, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7372286604278016,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (816,2268,0,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2268,0,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨23949780944613888,[7, 10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20166605784762624,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9563828357247232,[2, 7, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11005092347026176,[2, 7, 10, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7372286604278016,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (2,0) .done .done) .done)) .done))) .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (816,2268,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(0,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨23949780944613888,[7, 10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20166605784762624,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9563828357247232,[2, 7, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11005092347026176,[2, 7, 10, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7372286604278016,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR10RLL : native3View.lookup (816,2268,1,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2268,1,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨23949780944613888,[7, 10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20166605784762624,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9563828357247232,[2, 7, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11005092347026176,[2, 7, 10, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7372286604278016,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done))) .done)

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨23949780944613888,[7, 10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20166605784762624,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9563828357247232,[2, 7, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11005092347026176,[2, 7, 10, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7372286604278016,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) .done .done))) .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (816,2268,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(0,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨23949780944613888,[7, 10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20166605784762624,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9563828357247232,[2, 7, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11005092347026176,[2, 7, 10, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7372286604278016,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR11RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11RLL : native3View.lookup (816,2268,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2268,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR11RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR11RRL : native3View.lookup (816,2268,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2268,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (816,2268,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨41087206006149632,[7, 10, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4961936154927872,[7, 1, 11, 8, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3610691958722816,[2, 7, 1, 11, 3, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18879710204808960,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3518049713318656,[2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-12916323731298583,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (816,2269,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2269,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨41087206006149632,[7, 10, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4961936154927872,[7, 1, 11, 8, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3610691958722816,[2, 7, 1, 11, 3, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18879710204808960,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3518049713318656,[2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,1) (.branch (1,0) (.branch (2,0) .done .done) .done) .done)) .done))

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (816,2269,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨41087206006149632,[7, 10, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4961936154927872,[7, 1, 11, 8, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3610691958722816,[2, 7, 1, 11, 3, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18879710204808960,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3518049713318656,[2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨41087206006149632,[7, 10, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4961936154927872,[7, 1, 11, 8, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3610691958722816,[2, 7, 1, 11, 3, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18879710204808960,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3518049713318656,[2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)) .done))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨41087206006149632,[7, 10, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4961936154927872,[7, 1, 11, 8, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3610691958722816,[2, 7, 1, 11, 3, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18879710204808960,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3518049713318656,[2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done))

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (816,2269,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨26137924447939840,[2, 7, 1, 3, 5, 4, 12, 0]⟩,.terminal⟩,⟨⟨19623798991679744,[3, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨16498623880165120,[2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨9797246718143232,[2, 7, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-12916323731298583,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (816,2270,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2270,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨26137924447939840,[2, 7, 1, 3, 5, 4, 12, 0]⟩,.terminal⟩,⟨⟨19623798991679744,[3, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨16498623880165120,[2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨9797246718143232,[2, 7, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (2,3) .done (.branch (1,0) .done .done)))

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (816,2270,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨30977791858995712,[2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨20958300629627136,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨19462992759385088,[2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨658508789920000,[2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (816,2280,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2280,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨30977791858995712,[2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨20958300629627136,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨19462992759385088,[2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨658508789920000,[2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (816,2280,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(816,2280,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (816,2280,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0816B008
