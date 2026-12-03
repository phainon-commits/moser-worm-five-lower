import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B520
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨57884963477811200,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14172630560116736,[6, 2, 7, 1, 11, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,30130,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (768,30131,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,0,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (768,30131,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR02LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR02RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR02RLL : native3View.lookup (768,30131,1,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,1,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR02RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR02RRL : native3View.lookup (768,30131,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (768,30131,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (768,30131,3,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,3,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (768,30131,4,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,4,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,30131,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (768,30131,5,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,5,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR04RRL : native3View.lookup (768,30131,6,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,6,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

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

theorem source_R04 : hybridView.lookup (768,30131,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR05LRL : native3View.lookup (768,30131,7,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,7,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (768,30131,8,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,8,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,30131,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR06LLL : native3View.lookup (768,30131,9,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,9,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (768,30131,10,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,10,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR06LRL : native3View.lookup (768,30131,11,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,11,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (768,30131,12,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,12,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR06RLL : native3View.lookup (768,30131,13,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,13,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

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

theorem source_R06 : hybridView.lookup (768,30131,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR07LLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR07LLL : native3View.lookup (768,30131,14,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,14,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR07LRL : native3View.lookup (768,30131,15,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30131,15,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,30131,6,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (768,30132,0,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30132,0,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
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

theorem source_R08 : hybridView.lookup (768,30132,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09LL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR09LRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09RL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR09RLL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR09RRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR09RRL : native3View.lookup (768,30132,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30132,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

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

theorem source_R09 : hybridView.lookup (768,30132,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (768,30132,2,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30132,2,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (768,30132,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30132,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR10RRL : native3View.lookup (768,30132,4,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30132,4,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (768,30132,5,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30132,5,0),boxR10RRR,exactR10RRR,hit⟩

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

theorem source_R10 : hybridView.lookup (768,30132,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR11RLL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR11RLL : native3View.lookup (768,30132,6,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30132,6,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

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

theorem source_R11 : hybridView.lookup (768,30132,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR12RRL : native3View.lookup (768,30132,7,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30132,7,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R12 : hybridView.lookup (768,30132,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13LL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR13LRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR13LRL : native3View.lookup (768,30132,8,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30132,8,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,30132,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR14RLL : native3View.lookup (768,30132,9,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30132,9,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R14 : hybridView.lookup (768,30132,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15LLL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LLL : native3View.lookup (768,30132,10,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30132,10,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR15LRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR15LRL : native3View.lookup (768,30132,11,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30132,11,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,30132,7,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B520
