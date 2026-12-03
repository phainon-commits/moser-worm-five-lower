import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B164
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR00LLL : native3View.lookup (270,10521,13,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10521,13,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR00LRL : native3View.lookup (270,10521,14,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10521,14,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,10521,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR01L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR01LLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR01LLR : native3View.lookup (270,10524,8,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10524,8,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-1359848396685640,0),(0,2152720621883097)]

def boxR01LRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-1359848396685640,0),(0,1076360310941548)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR01LRR : native3View.lookup (270,10524,9,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10524,9,0),boxR01LRR,exactR01LRR,hit⟩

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

def boxR01R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨17826577453801472,[0, 8, 3, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨54231016584126464,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,10524,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR02LLL : native3View.lookup (270,10524,10,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10524,10,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR02LRL : native3View.lookup (270,10524,11,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10524,11,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

def boxR02R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨17826577453801472,[0, 8, 3, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨54231016584126464,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,10524,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨11050436304125184,[7, 12, 0, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19212364530718976,[1, 6, 4, 7, 0, 9, 8, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14431067811119360,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5404422165499392,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨5504433338344960,[4, 7, 0, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16454869888120064,[5, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,10533,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨11050436304125184,[7, 12, 0, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19212364530718976,[1, 6, 4, 7, 0, 9, 8, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14431067811119360,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5404422165499392,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨5504433338344960,[4, 7, 0, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16454869888120064,[5, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04LLR : native3View.lookup (270,10533,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10533,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨11050436304125184,[7, 12, 0, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19212364530718976,[1, 6, 4, 7, 0, 9, 8, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14431067811119360,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5404422165499392,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨5504433338344960,[4, 7, 0, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16454869888120064,[5, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done)))

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (270,10533,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10533,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨11050436304125184,[7, 12, 0, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19212364530718976,[1, 6, 4, 7, 0, 9, 8, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14431067811119360,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5404422165499392,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨5504433338344960,[4, 7, 0, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16454869888120064,[5, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,10533,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨24396172396290560,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨43388191140628736,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4273230501008640,[8, 5, 1, 4, 7, 0]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done))

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (270,10543,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10543,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨24396172396290560,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨43388191140628736,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4273230501008640,[8, 5, 1, 4, 7, 0]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done))

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (270,10543,4,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10543,4,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (270,10543,5,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10543,5,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,10543,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR06LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨17570103742650880,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨26661547968779520,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12953462423131392,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10918817660573952,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3953662242792192,[7, 0, 2, 5, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR06LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨17570103742650880,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨26661547968779520,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12953462423131392,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10918817660573952,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3953662242792192,[7, 0, 2, 5, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR06LRR : native3View.lookup (270,10553,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10553,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨17570103742650880,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨26661547968779520,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12953462423131392,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10918817660573952,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3953662242792192,[7, 0, 2, 5, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,10553,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,10566,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR08RL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR08RLL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR08RLL : native3View.lookup (270,10566,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10566,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR08RLR : native3View.lookup (270,10566,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10566,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,10566,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR09L : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR09RL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR09RLL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR09RLL : native3View.lookup (270,10566,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10566,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR09RRL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR09RRL : native3View.lookup (270,10566,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10566,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,9687242798473936),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,10566,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR10L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨49423074826217984,[6, 4, 7, 12, 0, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14649527789180160,[7, 12, 0, 2, 3, 10, 1, 6, 4]⟩,(.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨5560831695782656,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2163147618656000,[4, 7, 12, 0, 9, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨261012108091136,[0, 8, 3, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,3) .done .done))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR10RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR10RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨49423074826217984,[6, 4, 7, 12, 0, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14649527789180160,[7, 12, 0, 2, 3, 10, 1, 6, 4]⟩,(.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨5560831695782656,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2163147618656000,[4, 7, 12, 0, 9, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨261012108091136,[0, 8, 3, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR10RLR : native3View.lookup (270,10570,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10570,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨49423074826217984,[6, 4, 7, 12, 0, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14649527789180160,[7, 12, 0, 2, 3, 10, 1, 6, 4]⟩,(.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨5560831695782656,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2163147618656000,[4, 7, 12, 0, 9, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨261012108091136,[0, 8, 3, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,10570,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR11LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨38520799535148800,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16676289097586432,[7, 12, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6905523662473216,[7, 0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5800440425450240,[10, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4154541317269248,[4, 7, 12, 0, 8, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR11LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR11LRL : native3View.lookup (270,10588,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10588,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR11LRR : native3View.lookup (270,10588,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10588,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(-2719696793371279,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨38520799535148800,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16676289097586432,[7, 12, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6905523662473216,[7, 0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5800440425450240,[10, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4154541317269248,[4, 7, 12, 0, 8, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,10588,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-10878787173485114,-8159090380113836),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-10878787173485114,-8159090380113836),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-10878787173485114,-8159090380113836),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LLL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-10878787173485114,-9518938776799475),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (270,10596,2,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10596,2,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-9518938776799475,-8159090380113836),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (270,10596,3,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10596,3,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-10878787173485114,-8159090380113836),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-10878787173485114,-8159090380113836),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (2,1) (.branch (0,1) .done .done) .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,10596,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-8159090380113836,-5439393586742557),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-8159090380113836,-5439393586742557),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-8159090380113836,-5439393586742557),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LLL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-8159090380113836,-6799241983428197),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (270,10596,4,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10596,4,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-6799241983428197,-5439393586742557),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13LLR : native3View.lookup (270,10596,5,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10596,5,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-8159090380113836,-5439393586742557),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-8159090380113836,-5439393586742557),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,10596,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-8159090380113836,-5439393586742557),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-8159090380113836,-5439393586742557),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-8159090380113836,-5439393586742557),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-8159090380113836,-5439393586742557),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,6996342021120065),(-8159090380113836,-5439393586742557),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,10596,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(5895198126690366,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(-9518938776799475,-8159090380113836),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(5895198126690366,7074237752028440),(125567720098504814,127336279536511924),(0,3537118876014220),(-9518938776799475,-8159090380113836),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(5895198126690366,7074237752028440),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,10598,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B164
