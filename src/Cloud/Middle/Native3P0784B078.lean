import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B078
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR00L : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨13522616573955328,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨23268348546366208,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨10500347881868288,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨24766281035738112,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR00RL : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR00RLL : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨13522616573955328,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨23268348546366208,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨10500347881868288,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨24766281035738112,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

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

theorem source_R00 : hybridView.lookup (784,11148,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR01L : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR01LL : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨13534694971302656,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨10380703447128832,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨13338061790783488,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨34804133828712960,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,11150,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR02LRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨480227500090624,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨54543253904418048,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14417110763138048,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2617001870281216,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (784,11153,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11153,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,11153,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR03LRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨480227500090624,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨54543253904418048,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14417110763138048,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2617001870281216,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (784,11153,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11153,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR03RRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨480227500090624,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨54543253904418048,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14417110763138048,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2617001870281216,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (784,11153,2,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11153,2,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,11153,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR04L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨36898557093744128,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨15296187475627008,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨19862849468556800,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR04RL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR04RLL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

theorem exactR04RLL : native3View.lookup (784,11156,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11156,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨36898557093744128,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨15296187475627008,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨19862849468556800,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (784,11156,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(3537118876014220,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(3537118876014220,5305678314021330),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨37583836102321408,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨15296187475627008,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨19177570459979520,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR05RL : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR05RLL : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨37583836102321408,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨15296187475627008,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨19177570459979520,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,11160,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(3537118876014220,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR06L : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(3537118876014220,5305678314021330),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨38055007147541760,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨15296187475627008,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨18706399414759168,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR06RL : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR06RLL : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨38055007147541760,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨15296187475627008,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨18706399414759168,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (784,11161,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(3537118876014220,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(3537118876014220,5305678314021330),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨38715679417993728,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨14552530310017792,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨18789384309916416,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR07RLL : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨38715679417993728,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨14552530310017792,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨18789384309916416,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (784,11162,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,73689976583629588),(347964069427898905,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,73689976583629588),(347964069427898905,348406209287400683),(3537118876014220,5305678314021330),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨61185821968812288,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨10871772069115648,[7, 1, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(73100456770960552,73689976583629588),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR08RL : Box := [(73100456770960552,73689976583629588),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(73100456770960552,73689976583629588),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨61185821968812288,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨10871772069115648,[7, 1, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (784,11163,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(3537118876014220,5305678314021330),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨12459793178948096,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨25225754167370240,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨10510814290251520,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨23861232401358080,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09RL : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR09RLL : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨12459793178948096,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨25225754167370240,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨10510814290251520,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨23861232401358080,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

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

theorem source_R09 : hybridView.lookup (784,11164,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR10LL : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3739583090885509),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨12472165265780224,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨25687122862084096,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨10399222203070720,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨23499083706992896,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,11166,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(3537118876014220,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(3537118876014220,5305678314021330),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨11396969783937792,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨27183159788376832,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨10503121594845440,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨22974342870767872,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR11RL : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR11RLL : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨11396969783937792,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨27183159788376832,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨10503121594845440,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨22974342870767872,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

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

theorem source_R11 : hybridView.lookup (784,11168,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(3537118876014220,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(3537118876014220,5305678314021330),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨11409635560254464,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨27655480486259200,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨10399725871516928,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨22592752119897344,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR12RLL : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(73689976583629588,74279496396298625),(347964069427898905,348406209287400683),(5305678314021330,7074237752028440),(-3739583090885509,-3399620991714099),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨11409635560254464,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨27655480486259200,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨10399725871516928,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨22592752119897344,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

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

theorem source_R12 : hybridView.lookup (784,11169,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR13LRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨3178133430064896,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨53439098721644544,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15440361886218496,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (784,11172,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11172,0,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨3178133430064896,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨53439098721644544,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15440361886218496,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,1) .done .done)) .done)) .done))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,11172,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14LRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨3178133430064896,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨53439098721644544,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15440361886218496,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (784,11172,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11172,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR14RRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨3178133430064896,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨53439098721644544,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15440361886218496,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (784,11172,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11172,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (784,11172,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(3537118876014220,7074237752028440),(-3399620991714099,-3059658892542689),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR15L : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(3537118876014220,5305678314021330),(-3399620991714099,-3059658892542689),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨25059963294331392,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨14308208402371328,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨32689422341225216,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-3399620991714099,-3059658892542689),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR15RL : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-3399620991714099,-3059658892542689),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR15RLL : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-3399620991714099,-3059658892542689),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-3399620991714099,-3059658892542689),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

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

def boxR15RR : Box := [(73689976583629588,74279496396298625),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-3399620991714099,-3059658892542689),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨25059963294331392,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨14308208402371328,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨32689422341225216,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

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

theorem source_R15 : hybridView.lookup (784,11178,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B078
