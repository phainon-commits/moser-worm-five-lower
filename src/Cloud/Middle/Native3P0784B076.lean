import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B076
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR00LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨54959164807756544,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14592456536616960,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2505972693554432,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (784,11088,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11088,0,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,11088,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR01LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨54959164807756544,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14592456536616960,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2505972693554432,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR01LRR : native3View.lookup (784,11088,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11088,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR01RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨54959164807756544,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14592456536616960,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2505972693554432,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (784,11088,2,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11088,2,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,11088,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR02L : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨39977227986994176,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨13596784512062464,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨14071548237792000,[6, 2, 7, 10, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨4412033301079296,[7, 1, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR02RL : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR02RLL : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

theorem exactR02RLL : native3View.lookup (784,11093,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11093,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨39977227986994176,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨13596784512062464,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨14071548237792000,[6, 2, 7, 10, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨4412033301079296,[7, 1, 12, 0, 6, 2]⟩,.terminal⟩] .done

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

theorem source_R02 : hybridView.lookup (784,11093,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨40649378451539456,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨13596784512062464,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨14071548237792000,[6, 2, 7, 10, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨3739882836534016,[7, 1, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR03RL : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR03RLL : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨40649378451539456,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨13596784512062464,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨14071548237792000,[6, 2, 7, 10, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨3739882836534016,[7, 1, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (784,11094,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR04L : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨45578918990993920,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨12391055200485120,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨1967816104226304,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨12119803742222592,[7, 1, 3, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR04RL : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR04RLL : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(73689976583629588,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨45578918990993920,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨12391055200485120,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨1967816104226304,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨12119803742222592,[7, 1, 3, 12, 0, 6, 2]⟩,.terminal⟩] .done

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

theorem source_R04 : hybridView.lookup (784,11095,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3739583090885509),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3739583090885509),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨42910005319581696,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨29147588718346240,[6, 2, 7, 10, 1, 3, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3739583090885509),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR05RL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3739583090885509),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR05RLL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3739583090885509),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

theorem exactR05RLL : native3View.lookup (784,11097,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11097,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3739583090885509),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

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

def boxR05RR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-4079545190056918,-3739583090885509),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨42910005319581696,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨29147588718346240,[6, 2, 7, 10, 1, 3, 12, 0]⟩,.terminal⟩] .done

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

theorem source_R05 : hybridView.lookup (784,11097,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3739583090885509,-3399620991714099),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR06L : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3739583090885509,-3399620991714099),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨13224913869168640,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨11883783365321984,[7, 1, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨46948896803437312,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3739583090885509,-3399620991714099),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR06RL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3739583090885509,-3399620991714099),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR06RLL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3739583090885509,-3399620991714099),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

theorem exactR06RLL : native3View.lookup (784,11098,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11098,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3739583090885509,-3399620991714099),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3739583090885509,-3399620991714099),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨13224913869168640,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨11883783365321984,[7, 1, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨46948896803437312,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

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

theorem source_R06 : hybridView.lookup (784,11098,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨15500361162034432,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨20202202364889088,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨36355030511004416,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR07RLL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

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

def boxR07RR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨15500361162034432,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨20202202364889088,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨36355030511004416,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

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

theorem source_R07 : hybridView.lookup (784,11099,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR08L : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR08LL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨15500361162034432,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨20648561656898560,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨35908671218994944,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,11101,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨2586676986463488,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14830326152823296,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨54640590898641152,[6, 2, 7, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (784,11104,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11104,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR09RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨2586676986463488,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14830326152823296,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨54640590898641152,[6, 2, 7, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (784,11104,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11104,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,11104,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨59591616019394560,[6, 2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12465978018533376,[6, 2, 7, 1, 12, 0]⟩,.terminal⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done)))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,11105,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨36947901386326272,[6, 2, 7, 10, 1, 5, 4, 12, 0]⟩,.terminal⟩,⟨⟨3234877916281856,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨31874814735319808,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR11RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨36947901386326272,[6, 2, 7, 10, 1, 5, 4, 12, 0]⟩,.terminal⟩,⟨⟨3234877916281856,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨31874814735319808,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR11RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (784,11107,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11107,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-2719696793371279),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨36947901386326272,[6, 2, 7, 10, 1, 5, 4, 12, 0]⟩,.terminal⟩,⟨⟨3234877916281856,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨31874814735319808,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,11107,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨35926889036365568,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨15624609157631488,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨20506095843930880,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR12RLL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

theorem exactR12RLL : native3View.lookup (784,11109,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11109,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨35926889036365568,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨15624609157631488,[2, 7, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨20506095843930880,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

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

theorem source_R12 : hybridView.lookup (784,11109,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨15624609157631488,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨20967706377112064,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨35465278503184384,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR13RLL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3399620991714099,-3059658892542689),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨15624609157631488,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨20967706377112064,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨35465278503184384,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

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

theorem source_R13 : hybridView.lookup (784,11110,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨15624609157631488,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨21425189494332928,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨35007795385963520,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR14RLL : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73689976583629588,74279496396298625),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9418152720738551),(-3059658892542689,-2719696793371279),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨15624609157631488,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨21425189494332928,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨35007795385963520,[2, 7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩] .done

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

theorem source_R14 : hybridView.lookup (784,11111,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR15RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨36800461019654400,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15141880142512896,[2, 7, 1, 4, 12, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20115252875760640,[2, 7, 1, 3, 4, 12, 0, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR15RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (784,11117,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11117,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨36800461019654400,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15141880142512896,[2, 7, 1, 4, 12, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20115252875760640,[2, 7, 1, 3, 4, 12, 0, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (784,11117,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B076
