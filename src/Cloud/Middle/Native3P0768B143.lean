import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B143
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR00RLL : native3View.lookup (768,26214,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26214,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,26214,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,26214,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (768,26215,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26215,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (768,26215,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26215,1,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (768,26215,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨16659463574309888,[4, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨9349158704970496,[4, 6, 2, 1, 11]⟩,.terminal⟩,⟨⟨21447271589068288,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨1902123638812672,[4, 6, 2, 1, 12]⟩,.terminal⟩,⟨⟨5691676394454784,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17007900136311808,[4, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) .done (.branch (0,1) .done .done)))

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 12, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨16659463574309888,[4, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨9349158704970496,[4, 6, 2, 1, 11]⟩,.terminal⟩,⟨⟨21447271589068288,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨1902123638812672,[4, 6, 2, 1, 12]⟩,.terminal⟩,⟨⟨5691676394454784,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17007900136311808,[4, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) (.branch (0,0) .done .done) .done))))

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
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,26217,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨16659463574309888,[4, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨9349158704970496,[4, 6, 2, 1, 11]⟩,.terminal⟩,⟨⟨21447271589068288,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨1902123638812672,[4, 6, 2, 1, 12]⟩,.terminal⟩,⟨⟨5691676394454784,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17007900136311808,[4, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,26217,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR05RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR05RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨32550020225786112,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨5810392954493696,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨33697180857648128,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR05RRR : native3View.lookup (768,26218,0,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26218,0,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,26218,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR06RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR06RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

theorem exactR06RRL : native3View.lookup (768,26218,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26218,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,26218,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨32550020225786112,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨5810392954493696,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨33697180857648128,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (768,26218,2,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26218,2,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨32550020225786112,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨5810392954493696,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨33697180857648128,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (768,26218,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26218,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,26218,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨32550020225786112,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨5810392954493696,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨33697180857648128,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (768,26218,5,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26218,5,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨32550020225786112,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨5810392954493696,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨33697180857648128,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (768,26218,6,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26218,6,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,26218,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] (.branch (2,0) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,26218,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR10L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR10RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR10RRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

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

theorem source_R10 : hybridView.lookup (768,26220,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR11L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR11RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

def boxR11RLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (768,26220,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR12L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR12RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR12RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (768,26221,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR13L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR13RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

def boxR13RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (768,26221,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR14L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR14RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR14RRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (768,26222,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR15L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR15RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

def boxR15RLL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (768,26222,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B143
