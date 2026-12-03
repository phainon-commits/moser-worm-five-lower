import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B060
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR00LLL : native3View.lookup (784,10796,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10796,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR00LLR : native3View.lookup (784,10796,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10796,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (784,10796,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10796,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))))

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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,10796,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,10796,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR02LLR : native3View.lookup (784,10796,3,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10796,3,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (784,10796,4,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10796,4,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (784,10796,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10796,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR02RRL : native3View.lookup (784,10796,6,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10796,6,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (784,10796,7,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10796,7,0),boxR02RRR,exactR02RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,10796,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,10797,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR04LLL : native3View.lookup (784,10797,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10797,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR04LLR : native3View.lookup (784,10797,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10797,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR04RLR : native3View.lookup (784,10797,2,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10797,2,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (784,10797,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR05LLL : native3View.lookup (784,10797,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10797,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR05RLL : native3View.lookup (784,10797,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10797,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,10797,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (784,10797,5,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10797,5,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done) .done))

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR06RLR : native3View.lookup (784,10797,6,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10797,6,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,10797,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR07RLL : native3View.lookup (784,10798,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,10798,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (784,10798,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR08RLL : native3View.lookup (784,10798,2,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,2,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (784,10798,3,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,3,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR08RRL : native3View.lookup (784,10798,4,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,4,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (784,10798,5,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,5,0),boxR08RRR,exactR08RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,10798,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR09LLL : native3View.lookup (784,10798,6,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,6,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR09RLL : native3View.lookup (784,10798,7,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,7,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,10798,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR10LLL : native3View.lookup (784,10798,8,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,8,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (784,10798,9,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,9,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR10LRL : native3View.lookup (784,10798,10,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,10,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (784,10798,11,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,11,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (784,10798,12,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10798,12,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-339962099171410,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,10798,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (784,10801,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (784,10801,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (784,10801,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (784,10801,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,10801,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (784,10801,4,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,4,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (784,10801,5,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,5,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (784,10801,6,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,6,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (784,10801,7,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,7,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,10801,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (784,10801,8,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,8,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (784,10801,9,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,9,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13LRL : native3View.lookup (784,10801,10,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,10,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (784,10801,11,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,11,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,10801,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (784,10801,12,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,12,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (784,10801,13,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,13,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (784,10801,14,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,14,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (784,10801,15,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,15,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (784,10801,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (784,10801,16,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,16,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (784,10801,17,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,17,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (784,10801,18,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,18,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (784,10801,19,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,19,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (784,10801,20,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,20,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (784,10801,21,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10801,21,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (784,10801,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B060
