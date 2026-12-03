import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (625,2026,5,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2026,5,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LLR : native3View.lookup (625,2026,6,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2026,6,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(0,3537118876014220),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (625,2026,7,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2026,7,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RLL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RLR : native3View.lookup (625,2026,8,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2026,8,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RRL : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(0,3537118876014220),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RRR : native3View.lookup (625,2026,9,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2026,9,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,2026,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (625,2026,10,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2026,10,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (625,2026,11,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2026,11,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(0,3537118876014220),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (1,1) (.branch (2,1) .done .done) .done) .done) .done))

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01LRR : native3View.lookup (625,2026,12,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2026,12,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RLL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR01RLR : native3View.lookup (625,2026,13,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2026,13,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRL : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(0,3537118876014220),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (625,2026,14,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2026,14,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,2026,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 3, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,2026,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def boxR03L : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 5]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,2026,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 3, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (625,2026,15,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2026,15,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,2026,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨24607760601313280,[0, 7, 3, 5, 12]⟩,.terminal⟩,⟨⟨16624024683288832,[5, 0, 9, 7, 10, 3]⟩,.terminal⟩,⟨⟨9800759598349568,[0, 7, 3, 11, 5]⟩,.terminal⟩,⟨⟨8272455639072512,[5, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨7492575030058496,[0, 7, 3, 4, 12]⟩,.terminal⟩,⟨⟨5260018485845248,[7, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done (.branch (2,0) .done .done))) .done)) .done)

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RLL : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05RLR : native3View.lookup (625,2032,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2032,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨24607760601313280,[0, 7, 3, 5, 12]⟩,.terminal⟩,⟨⟨16624024683288832,[5, 0, 9, 7, 10, 3]⟩,.terminal⟩,⟨⟨9800759598349568,[0, 7, 3, 11, 5]⟩,.terminal⟩,⟨⟨8272455639072512,[5, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨7492575030058496,[0, 7, 3, 4, 12]⟩,.terminal⟩,⟨⟨5260018485845248,[7, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,3) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done)

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (625,2032,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2032,1,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,2032,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨24607760601313280,[0, 7, 3, 5, 12]⟩,.terminal⟩,⟨⟨16624024683288832,[5, 0, 9, 7, 10, 3]⟩,.terminal⟩,⟨⟨9800759598349568,[0, 7, 3, 11, 5]⟩,.terminal⟩,⟨⟨8272455639072512,[5, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨7492575030058496,[0, 7, 3, 4, 12]⟩,.terminal⟩,⟨⟨5260018485845248,[7, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) .done .done)))) .done)) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨24607760601313280,[0, 7, 3, 5, 12]⟩,.terminal⟩,⟨⟨16624024683288832,[5, 0, 9, 7, 10, 3]⟩,.terminal⟩,⟨⟨9800759598349568,[0, 7, 3, 11, 5]⟩,.terminal⟩,⟨⟨8272455639072512,[5, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨7492575030058496,[0, 7, 3, 4, 12]⟩,.terminal⟩,⟨⟨5260018485845248,[7, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)) .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨24607760601313280,[0, 7, 3, 5, 12]⟩,.terminal⟩,⟨⟨16624024683288832,[5, 0, 9, 7, 10, 3]⟩,.terminal⟩,⟨⟨9800759598349568,[0, 7, 3, 11, 5]⟩,.terminal⟩,⟨⟨8272455639072512,[5, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨7492575030058496,[0, 7, 3, 4, 12]⟩,.terminal⟩,⟨⟨5260018485845248,[7, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done)) .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (625,2032,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2032,2,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,2032,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (625,2036,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08L : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR08LL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR08LLR : native3View.lookup (625,2036,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2036,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 11, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,2036,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR09LL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR09LLR : native3View.lookup (625,2037,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2037,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 11, 5, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,7819128280942424),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 11, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,2037,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 5, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 11, 5, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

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

theorem source_R10 : hybridView.lookup (625,2038,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11L : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR11LL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR11LLR : native3View.lookup (625,2038,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2038,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 11, 5, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 11, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,2038,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 11, 5, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,2039,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR13LL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (625,2039,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2039,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 11, 5, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7819128280942424,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 11, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,2039,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,2041,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(8159090380113834,8839014578456653),(-10763603109415486,-10225422953944712),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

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

theorem source_R15 : hybridView.lookup (625,2044,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B036
