import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR00LL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (625,1702,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1702,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LRL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (625,1702,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1702,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LRR : native3View.lookup (625,1702,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1702,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RRL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (625,1702,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR01LL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR01LRL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR01LRR : native3View.lookup (625,1702,3,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1702,3,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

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

theorem source_R01 : hybridView.lookup (625,1702,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 4 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 4 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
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

theorem source_R02 : hybridView.lookup (625,1702,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,1702,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR04LL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (625,1703,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1703,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨20116869902149632,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨35689642540258816,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨16251081595519488,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 4 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LRL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (625,1703,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1703,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨20116869902149632,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨35689642540258816,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨16251081595519488,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 4 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨20116869902149632,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨35689642540258816,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨16251081595519488,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) (.branch (2,0) (.branch (1,1) (.branch (2,3) .done .done) .done) .done) .done))

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨20116869902149632,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨35689642540258816,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨16251081595519488,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (625,1703,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR05LL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨20116869902149632,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨35689642540258816,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨16251081595519488,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LRL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨20116869902149632,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨35689642540258816,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨16251081595519488,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 4 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05RL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨20116869902149632,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨35689642540258816,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨16251081595519488,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 4 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RRL : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(68384298269608258,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨20116869902149632,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨35689642540258816,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨16251081595519488,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (625,1703,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨30132946689279232,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨41924647348648704,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR06RLL : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR06RLL : native3View.lookup (625,1704,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1704,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨30132946689279232,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨41924647348648704,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,1704,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨30132946689279232,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨41924647348648704,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR07RLL : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR07RLR : native3View.lookup (625,1704,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1704,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨30132946689279232,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨41924647348648704,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,1704,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR08LRL : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR08LRL : native3View.lookup (625,1705,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1705,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 5, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RLL : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR08RLL : native3View.lookup (625,1705,1,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1705,1,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 5, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RRL : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR08RRL : native3View.lookup (625,1705,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1705,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 5, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,1705,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR09LLL : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR09LLL : native3View.lookup (625,1705,3,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1705,3,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 5, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR09LRL : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 5, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR09RLL : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR09RLL : native3View.lookup (625,1705,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1705,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 5, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR09RRL : native3View.lookup (625,1705,5,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1705,5,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 5, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,1705,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR10LL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR10LLL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR10LLL : native3View.lookup (625,1710,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR10LLR : native3View.lookup (625,1710,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR10LRL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR10LRL : native3View.lookup (625,1710,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR10LRR : native3View.lookup (625,1710,3,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,3,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RLL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR10RLL : native3View.lookup (625,1710,4,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,4,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR10RLR : native3View.lookup (625,1710,5,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,5,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RRL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR10RRL : native3View.lookup (625,1710,6,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,6,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,1710,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RLL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11RLL : native3View.lookup (625,1710,7,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,7,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11RLR : native3View.lookup (625,1710,8,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,8,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RRL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11RRL : native3View.lookup (625,1710,9,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,9,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,1710,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR12LL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR12LLL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR12LLL : native3View.lookup (625,1710,10,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,10,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR12LLR : native3View.lookup (625,1710,11,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,11,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR12LRL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR12LRL : native3View.lookup (625,1710,12,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,12,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR12LRR : native3View.lookup (625,1710,13,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,13,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR12RL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR12RLL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR12RLL : native3View.lookup (625,1710,14,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,14,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR12RLR : native3View.lookup (625,1710,15,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,15,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR12RRL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR12RRL : native3View.lookup (625,1710,16,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,16,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR12RRR : native3View.lookup (625,1710,17,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,17,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,1710,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR13RLL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR13RLL : native3View.lookup (625,1710,18,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,18,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-4305441243766195,0),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR13RLR : native3View.lookup (625,1710,19,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,19,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR13RRL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR13RRL : native3View.lookup (625,1710,20,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,20,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR13RRR : native3View.lookup (625,1710,21,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,21,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,1710,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR14LL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR14LLL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR14LLL : native3View.lookup (625,1710,22,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,22,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 4, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR14LRL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR14LRL : native3View.lookup (625,1710,23,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,23,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 11, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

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

def boxR14R : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,1710,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15LL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15LLL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR15LLL : native3View.lookup (625,1710,24,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,24,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15LRL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR15LRL : native3View.lookup (625,1710,25,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,25,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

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

def boxR15R : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15RLL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR15RLL : native3View.lookup (625,1710,26,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,26,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15RRL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR15RRL : native3View.lookup (625,1710,27,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1710,27,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,1710,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B014
