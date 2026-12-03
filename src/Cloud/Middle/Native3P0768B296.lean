import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B296
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 10, 1, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨19378380594323968,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20212919430958592,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32243200145726720,[10, 1, 11, 8, 5, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 2 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨223093866918656,[7, 1, 11, 8, 12, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,28191,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨19378380594323968,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20212919430958592,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32243200145726720,[10, 1, 11, 8, 5, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 2 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨223093866918656,[7, 1, 11, 8, 12, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR01RRL : native3View.lookup (768,28191,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28191,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,28191,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨19378380594323968,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20212919430958592,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32243200145726720,[10, 1, 11, 8, 5, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 2 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨223093866918656,[7, 1, 11, 8, 12, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR02RLL : native3View.lookup (768,28191,1,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28191,1,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (768,28191,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28191,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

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

theorem source_R02 : hybridView.lookup (768,28191,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR03LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨25480413322256640,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨26308722727424256,[7, 1, 11, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨20268457988247040,[6, 2, 7, 10, 1, 11, 8, 12, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (768,28195,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28195,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR03LRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨25480413322256640,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨26308722727424256,[7, 1, 11, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨20268457988247040,[6, 2, 7, 10, 1, 11, 8, 12, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (768,28195,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28195,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨25480413322256640,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨26308722727424256,[7, 1, 11, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨20268457988247040,[6, 2, 7, 10, 1, 11, 8, 12, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,28195,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨53145302277252096,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10453435370631936,[2, 1, 8, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5470263141917952,[6, 2, 7, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2220662143179264,[2, 1, 12, 0, 9, 6]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨767931104946688,[6, 2, 7, 1, 11, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,28199,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR05LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR05LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨22218350917882624,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5279861538817280,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44559381581228032,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR05LLR : native3View.lookup (768,28204,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28204,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR05LRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨22218350917882624,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5279861538817280,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44559381581228032,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR05LRR : native3View.lookup (768,28204,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28204,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR05RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR05RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨22218350917882624,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5279861538817280,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44559381581228032,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (768,28204,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28204,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR05RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨22218350917882624,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5279861538817280,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44559381581228032,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (768,28204,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28204,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,28204,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨62163866762509568,[5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9893727275418368,[6, 2, 7, 1, 12, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) .done .done)))

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR06RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (768,28212,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28212,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨62163866762509568,[5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9893727275418368,[6, 2, 7, 1, 12, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) .done .done)))

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,28212,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR07LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR07LLL : native3View.lookup (768,28212,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28212,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR07LLR : native3View.lookup (768,28212,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28212,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR07LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (768,28212,3,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28212,3,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (768,28212,4,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28212,4,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 0 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨62163866762509568,[5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9893727275418368,[6, 2, 7, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,28212,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨65623751295374848,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6433842742553088,[2, 1, 11, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR08LRL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR08LRL : native3View.lookup (768,28218,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28218,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨65623751295374848,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6433842742553088,[2, 1, 11, 12, 0, 6]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done .done)))

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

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

def boxR08R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨65623751295374848,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6433842742553088,[2, 1, 11, 12, 0, 6]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,28218,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨59660178446899456,[0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12397415591028480,[12, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (768,28231,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28231,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (768,28231,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28231,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨59660178446899456,[0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12397415591028480,[12, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (768,28231,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨59660178446899456,[0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12397415591028480,[12, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨59660178446899456,[0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12397415591028480,[12, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,28231,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR11LLL : native3View.lookup (768,28234,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28234,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(70742377520284405,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(70742377520284405,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR11LRL : native3View.lookup (768,28234,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28234,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(70742377520284405,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨46200253707315968,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23030277635380480,[6, 2, 7, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1505571247376896,[5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1321491447854592,[1, 11, 5, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,28234,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨20752548091107072,[9, 6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16712297840241664,[9, 6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15447889785322752,[9, 6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10343530792406528,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8801327528849920,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨20752548091107072,[9, 6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16712297840241664,[9, 6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15447889785322752,[9, 6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10343530792406528,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8801327528849920,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) (.branch (2,3) .done (.branch (1,0) (.branch (2,1) (.branch (0,0) .done .done) .done) .done)) .done)))

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (768,28239,0,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28239,0,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨20752548091107072,[9, 6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16712297840241664,[9, 6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15447889785322752,[9, 6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10343530792406528,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8801327528849920,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,28239,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR13LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 10, 1, 3]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR13LRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 10, 1, 3]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR13LRR : native3View.lookup (768,28243,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28243,3,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR13RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 10, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR13RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

theorem exactR13RRR : native3View.lookup (768,28243,4,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28243,4,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,28243,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (768,28243,7,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28243,7,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]

def boxR14RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (768,28243,8,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28243,8,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) .done .done) .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,28243,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (768,28243,12,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28243,12,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (2,0) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)) .done) .done)

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (768,28243,13,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28243,13,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (768,28243,14,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28243,14,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,28243,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B296
