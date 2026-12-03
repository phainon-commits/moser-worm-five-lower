import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B620
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR00RLL : native3View.lookup (768,34224,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34224,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (768,34224,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34224,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (768,34224,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,34231,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (768,34231,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34231,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (768,34231,2,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34231,2,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,34231,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,34231,6,0) = some boxR03 := by native_decide

def boxR04 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR04LRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (768,34234,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34234,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(5305678314021330,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (768,34234,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34234,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR04RRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(5305678314021330,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (768,34234,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34234,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,34234,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,34238,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (768,34238,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34238,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (768,34238,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34238,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,34238,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (768,34238,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34238,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (768,34238,3,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34238,3,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (768,34238,4,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34238,4,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (768,34238,5,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34238,5,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,34238,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (768,34238,11,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34238,11,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (768,34238,12,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34238,12,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) .done (.branch (1,1) .done .done)) .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR08RLL : native3View.lookup (768,34238,13,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34238,13,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (2,0) (.branch (1,3) (.branch (1,1) (.branch (2,1) .done .done) .done) .done) .done)

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (768,34238,14,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34238,14,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,34238,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,34243,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (768,34243,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34243,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (768,34243,2,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34243,2,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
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

theorem source_R10 : hybridView.lookup (768,34243,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,34243,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR12LLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR12LLL : native3View.lookup (768,34252,3,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34252,3,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨23336093067743744,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4603798992577536,[2, 1, 5, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15620094288613888,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2832689277533184,[6, 2, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7088248644841216,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18576669766618368,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 8 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR12LRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (768,34252,4,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34252,4,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨23336093067743744,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4603798992577536,[2, 1, 5, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15620094288613888,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2832689277533184,[6, 2, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7088248644841216,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18576669766618368,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 8 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (768,34252,5,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34252,5,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨23336093067743744,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4603798992577536,[2, 1, 5, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15620094288613888,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2832689277533184,[6, 2, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7088248644841216,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18576669766618368,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 8 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,34252,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (768,34255,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34255,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (768,34255,2,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34255,2,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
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

theorem source_R13 : hybridView.lookup (768,34255,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,34255,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨34698832351761920,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4361148421462528,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7134532839748096,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨353409418635264,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18656512449419008,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6853158556901120,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)))

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,34257,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B620
