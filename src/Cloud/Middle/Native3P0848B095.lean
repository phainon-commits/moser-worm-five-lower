import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B095
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,2848,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01L : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RL : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR01RLL : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR01RRL : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩] .done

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

theorem source_R01 : hybridView.lookup (848,2848,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (848,2849,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2849,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (848,2849,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2849,1,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (848,2849,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]

def boxR03RLL : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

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

theorem source_R03 : hybridView.lookup (848,2849,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04L : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR04RLL : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩] .done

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

theorem source_R04 : hybridView.lookup (848,2849,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR05LL : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR05LRL : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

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

def boxR05R : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR05RL : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR05RLL : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (848,2850,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2850,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (848,2850,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2850,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR05RRL : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (848,2850,2,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2850,2,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (848,2850,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2850,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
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

theorem source_R05 : hybridView.lookup (848,2850,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR06LL : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR06LRL : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR06LRR : native3View.lookup (848,2850,4,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2850,4,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR06RL : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR06RLL : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR06RLR : native3View.lookup (848,2850,5,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2850,5,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR06RRL : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (848,2850,6,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2850,6,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (848,2850,7,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2850,7,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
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

theorem source_R06 : hybridView.lookup (848,2850,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨24504744736427776,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨19966468601222912,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨18918877929582336,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8667502770694912,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,2856,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]

def boxR08LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (848,2856,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2856,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨24504744736427776,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨19966468601222912,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨18918877929582336,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8667502770694912,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) .done .done)))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (848,2856,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨24504744736427776,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨19966468601222912,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨18918877929582336,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8667502770694912,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) (.branch (1,0) .done .done) .done)))

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR09RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩] .done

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

theorem source_R09 : hybridView.lookup (848,2856,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,14148475504056880),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨24504744736427776,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨19966468601222912,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨18918877929582336,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8667502770694912,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) (.branch (1,0) .done .done) .done)))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(10611356628042660,14148475504056880),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,2856,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨16405167207308032,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17252480076139776,[2, 10, 1, 4, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨751765692344832,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17698685111727104,[9, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 2 8 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16496403343811840,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3453092606596352,[2, 1, 11, 4, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (848,2857,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LL : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]

def boxR12LLL : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR12LLL : native3View.lookup (848,2857,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2857,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨16405167207308032,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17252480076139776,[2, 10, 1, 4, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨751765692344832,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17698685111727104,[9, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 2 8 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16496403343811840,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3453092606596352,[2, 1, 11, 4, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (848,2857,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨8225511947952384,[9, 6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4926222535332864,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9258944088888320,[6, 2, 7, 10, 1, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨8535236238015488,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16012740271122432,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25098938956616448,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (848,2858,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LL : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]

def boxR14LLL : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (848,2858,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2858,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨8225511947952384,[9, 6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4926222535332864,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9258944088888320,[6, 2, 7, 10, 1, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨8535236238015488,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16012740271122432,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25098938956616448,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (848,2858,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(7074237752028440,14148475504056880),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨8225511947952384,[9, 6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4926222535332864,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9258944088888320,[6, 2, 7, 10, 1, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨8535236238015488,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16012740271122432,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25098938956616448,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(2039772595028458,2719696793371278),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (848,2858,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B095
