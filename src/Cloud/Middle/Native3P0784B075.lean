import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B075
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨16005966311210496,[7, 1, 4, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23777561840111872,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1034478319665664,[6, 2, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13088085881713408,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18151501685226496,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨16005966311210496,[7, 1, 4, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23777561840111872,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1034478319665664,[6, 2, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13088085881713408,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18151501685226496,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))))

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR00RRL : native3View.lookup (784,11075,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11075,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨16005966311210496,[7, 1, 4, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23777561840111872,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1034478319665664,[6, 2, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13088085881713408,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18151501685226496,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))))

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,11075,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨11698337293590272,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3814405617644544,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨21391789183787008,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6834105012045568,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17296000805236992,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3026610977991936,[6, 2, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7996345147631616,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01LRL : native3View.lookup (784,11079,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11079,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨11698337293590272,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3814405617644544,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨21391789183787008,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6834105012045568,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17296000805236992,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3026610977991936,[6, 2, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7996345147631616,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (0,3) .done (.branch (2,0) (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done .done)))) .done)) .done)

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨11698337293590272,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3814405617644544,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨21391789183787008,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6834105012045568,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17296000805236992,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3026610977991936,[6, 2, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7996345147631616,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,11079,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨11698337293590272,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3814405617644544,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨21391789183787008,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6834105012045568,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17296000805236992,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3026610977991936,[6, 2, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7996345147631616,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02LLR : native3View.lookup (784,11079,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11079,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨11698337293590272,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3814405617644544,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨21391789183787008,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6834105012045568,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17296000805236992,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3026610977991936,[6, 2, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7996345147631616,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (784,11079,2,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11079,2,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨11698337293590272,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3814405617644544,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨21391789183787008,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6834105012045568,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17296000805236992,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3026610977991936,[6, 2, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7996345147631616,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,11079,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨29424515777503744,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22767451480019456,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13358405867398400,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6507220913006336,[6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨29424515777503744,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22767451480019456,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13358405867398400,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6507220913006336,[6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (784,11080,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11080,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨29424515777503744,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22767451480019456,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13358405867398400,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6507220913006336,[6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,11080,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (784,11082,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LLR : native3View.lookup (784,11082,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (784,11082,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (784,11082,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (784,11082,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (784,11082,4,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,4,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (784,11082,5,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,5,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (784,11082,6,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,6,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (784,11082,7,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,7,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,11082,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (784,11082,8,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,8,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (784,11082,9,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,9,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (784,11082,10,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,10,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (784,11082,11,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,11,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 12]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (2,3) .done (.branch (0,1) (.branch (0,0) (.branch (1,1) .done .done) .done) .done)) .done)))

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,11082,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (784,11082,12,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,12,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (784,11082,13,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,13,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (784,11082,14,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,14,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (784,11082,15,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11082,15,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,11082,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,11082,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,11082,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (784,11083,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11083,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (784,11083,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11083,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (784,11083,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11083,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (784,11083,3,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11083,3,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,11083,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (784,11083,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11083,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,11083,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (784,11083,5,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11083,5,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (784,11083,6,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11083,6,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (784,11083,7,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11083,7,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (784,11083,8,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11083,8,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 12]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,11083,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,11083,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (784,11083,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-4759469388399738,-4079545190056918),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR15L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-4759469388399738,-4079545190056918),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨38682102084593664,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨12039543679159040,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨14102436485509376,[6, 2, 7, 10, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨7233511788665856,[6, 2, 7, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-4759469388399738,-4079545190056918),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR15RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-4759469388399738,-4079545190056918),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR15RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-4759469388399738,-4079545190056918),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

theorem exactR15RLL : native3View.lookup (784,11085,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11085,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-4759469388399738,-4079545190056918),(-11839963420357035,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-4759469388399738,-4079545190056918),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨38682102084593664,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨12039543679159040,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨14102436485509376,[6, 2, 7, 10, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨7233511788665856,[6, 2, 7, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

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

theorem source_R15 : hybridView.lookup (784,11085,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B075
