import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B694
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR00LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,1768559438007110),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR00RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,1768559438007110),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR00RLR : native3View.lookup (768,35359,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35359,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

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

theorem source_R00 : hybridView.lookup (768,35359,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR01RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR01RLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR01RLL : native3View.lookup (768,35359,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35359,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (768,35359,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR02LRL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (768,35359,2,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35359,2,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR02RRL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (768,35359,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35359,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,35359,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR03LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR03LLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,1768559438007110),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR03LLR : native3View.lookup (768,35359,4,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35359,4,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,1768559438007110),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (768,35359,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (768,35359,5,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35359,5,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (768,35359,6,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35359,6,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR04RLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (768,35359,7,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35359,7,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,35359,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR05LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,1768559438007110),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR05RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR05RLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,1768559438007110),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR05RLR : native3View.lookup (768,35360,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35360,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,35360,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,35360,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR07LRL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (768,35360,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35360,1,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (768,35360,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35360,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,35360,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR08LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,1768559438007110),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR08LLR : native3View.lookup (768,35360,3,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35360,3,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08RLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,1768559438007110),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,35360,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR09LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR09LLL : native3View.lookup (768,35360,4,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35360,4,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR09LLR : native3View.lookup (768,35360,5,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35360,5,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR09RLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (768,35360,6,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35360,6,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR09RLR : native3View.lookup (768,35360,7,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35360,7,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (768,35360,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR10LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,1768559438007110),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR10RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,1768559438007110),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR10RLR : native3View.lookup (768,35363,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35363,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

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

theorem source_R10 : hybridView.lookup (768,35363,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR11RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR11RLL : native3View.lookup (768,35363,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35363,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,35363,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,35363,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR13LRL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (768,35363,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35363,2,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13RRL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (768,35363,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35363,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (768,35363,4,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35363,4,0),boxR13RRR,exactR13RRR,hit⟩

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

theorem source_R13 : hybridView.lookup (768,35363,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,1768559438007110),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR14LLR : native3View.lookup (768,35363,5,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35363,5,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR14RLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,1768559438007110),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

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

theorem source_R14 : hybridView.lookup (768,35363,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LLL : native3View.lookup (768,35363,6,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35363,6,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LLR : native3View.lookup (768,35363,7,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35363,7,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]

def boxR15RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (768,35363,8,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35363,8,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR15RLR : native3View.lookup (768,35363,9,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35363,9,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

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

theorem source_R15 : hybridView.lookup (768,35363,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B694
