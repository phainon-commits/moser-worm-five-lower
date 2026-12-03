import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B144
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (768,26225,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26225,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (768,26225,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26225,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (768,26225,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,26225,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (768,26225,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26225,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (768,26225,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (0,0) (.branch (2,1) .done .done) .done)) .done)) .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,26225,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (768,26226,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26226,0,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,26226,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,26226,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (768,26227,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26227,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,26227,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR07RRL : native3View.lookup (768,26227,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26227,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,26227,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR08RL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR08RRL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,26230,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR09RRL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

theorem exactR09RRL : native3View.lookup (768,26230,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26230,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,26230,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)) .done))) .done)

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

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

def boxR10R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10RL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 12, 4]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (0,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done)

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,26230,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,26230,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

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

def boxR12R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,26230,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,26230,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR14LLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,0) .done (.branch (1,3) .done .done)))

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨31864872866622208,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨10090436124678400,[6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨30102285046627328,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨31864872866622208,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨10090436124678400,[6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨30102285046627328,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,26232,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR15LLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

theorem exactR15LLR : native3View.lookup (768,26232,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26232,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨31864872866622208,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨10090436124678400,[6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨30102285046627328,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨31864872866622208,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨10090436124678400,[6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨30102285046627328,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,26232,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B144
