import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR00LLL : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done))))

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(8842797190035550,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨28829646242727680,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11233449270871808,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨31994498524328448,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR00LRL : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (848,204,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,204,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(8842797190035550,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨28829646242727680,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11233449270871808,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨31994498524328448,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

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

def boxR00R : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,204,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR01RLL : native3View.lookup (848,211,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,211,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (848,211,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,211,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (848,211,2,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,211,2,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (848,211,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 12]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (848,211,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR03LRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(0,679924198342819),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨17324393703322880,[6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23760048138502912,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24476384387817984,[6, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6496767808284160,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (848,214,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,214,0,0),boxR03LRR,exactR03LRR,hit⟩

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

def boxR03R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨17324393703322880,[6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23760048138502912,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24476384387817984,[6, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6496767808284160,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (848,214,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR04RLR : native3View.lookup (848,216,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,216,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R04 : hybridView.lookup (848,216,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (848,216,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR06LLL : native3View.lookup (848,216,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,216,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (848,216,2,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,216,2,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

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

def boxR06R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,216,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR07LL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR07LLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,679924198342819),(-4305441243766195,-3229080932824647)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨28640964848842240,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3874797849092096,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨21991826958431744,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17550004381561856,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR07LRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,679924198342819),(-4305441243766195,-3229080932824647)]

theorem exactR07LRL : native3View.lookup (848,218,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,218,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨28640964848842240,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3874797849092096,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨21991826958431744,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17550004381561856,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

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

def boxR07R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07RLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,679924198342819),(-3229080932824647,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (848,218,1,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,218,1,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨28640964848842240,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3874797849092096,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨21991826958431744,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17550004381561856,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,679924198342819),(-3229080932824647,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (848,218,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,218,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨28640964848842240,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3874797849092096,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨21991826958431744,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17550004381561856,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,218,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR08RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(8842797190035550,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨43226937806930432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨28830656230997504,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (848,219,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR09LL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR09LLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2039772595028458),(-4305441243766195,-3229080932824647)]

theorem exactR09LLL : native3View.lookup (848,219,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,219,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(8842797190035550,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨43226937806930432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨28830656230997504,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (848,219,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR10LLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR10LLL : native3View.lookup (848,231,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,231,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(8842797190035550,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨43227947795200000,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨28829646242727936,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10LRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (848,231,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,231,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(8842797190035550,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨43227947795200000,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨28829646242727936,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR10RRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR10RRL : native3View.lookup (848,231,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,231,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(8842797190035550,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨43227947795200000,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨28829646242727936,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,231,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (848,232,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,232,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R11 : hybridView.lookup (848,232,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (848,232,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR13LLL : native3View.lookup (848,232,1,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,232,1,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (848,232,2,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,232,2,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR13LRL : native3View.lookup (848,232,3,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,232,3,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (848,232,4,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,232,4,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR13RLL : native3View.lookup (848,232,5,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,232,5,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (848,232,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨33752191899776768,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨14340070833389824,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12211426037238016,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11753905267523328,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (848,233,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨33752191899776768,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨14340070833389824,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12211426037238016,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11753905267523328,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨33752191899776768,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨14340070833389824,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12211426037238016,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11753905267523328,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,1) .done .done))

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (848,233,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B002
