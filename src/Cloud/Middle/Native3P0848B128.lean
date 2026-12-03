import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B128
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(0,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]

def boxR00LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (848,3603,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3603,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]

def boxR00RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00RLL : native3View.lookup (848,3603,3,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3603,3,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (848,3603,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (848,3603,4,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3603,4,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR01LRR : native3View.lookup (848,3603,5,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3603,5,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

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

theorem source_R01 : hybridView.lookup (848,3603,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (848,3607,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3607,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (848,3607,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3607,1,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (848,3607,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]

def boxR03LLL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03LLL : native3View.lookup (848,3607,2,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3607,2,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]

def boxR03RLL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (848,3607,3,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3607,3,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-1076360310941549,0)]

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

def boxR03RR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR03RRL : native3View.lookup (848,3607,4,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3607,4,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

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

theorem source_R03 : hybridView.lookup (848,3607,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (848,3607,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (848,3607,5,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3607,5,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (848,3607,6,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3607,6,0),boxR05LRR,exactR05LRR,hit⟩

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

def boxR05R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (848,3607,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR06LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (848,3611,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3611,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,3611,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (848,3611,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3611,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07LRL : native3View.lookup (848,3611,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3611,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,3611,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨10415673141021696,[8, 5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨14855642430120448,[2, 1, 11, 3, 8, 4, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26702823520796672,[6, 2, 7, 1, 3, 8, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨5913149152335360,[2, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11288313077269248,[6, 2, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2881992716384512,[2, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (848,3613,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(0,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (848,3614,0,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3614,0,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (1,1) (.branch (1,0) .done (.branch (2,1) .done .done)) .done) .done))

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

theorem source_R09 : hybridView.lookup (848,3614,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(0,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (2,1) .done .done)) .done))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,3614,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (848,3614,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (848,3615,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3615,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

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

theorem source_R12 : hybridView.lookup (848,3615,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR13LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (848,3615,1,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3615,1,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (848,3615,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (848,3615,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR15LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨19664389590673664,[3, 5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨40945525590475520,[6, 2, 7, 1, 3, 8, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨11447678856778752,[2, 1, 3, 8, 5, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (848,3622,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3622,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨19664389590673664,[3, 5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨40945525590475520,[6, 2, 7, 1, 3, 8, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨11447678856778752,[2, 1, 3, 8, 5, 12, 0, 6]⟩,.terminal⟩] (.branch (2,3) .done (.branch (1,0) .done (.branch (0,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)))

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (848,3622,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B128
