import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,2970,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 4, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (366,2971,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2971,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (366,2971,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2971,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,2971,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (366,2971,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2971,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,1) .done .done))) .done))) .done)

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,2971,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03LL : Box := [(7074237752028440,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 7, 0, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03LRL : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (366,3014,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,3014,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(7074237752028440,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 7, 0, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (366,3014,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,3014,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,3014,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(7074237752028440,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(7074237752028440,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LL : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨69667992621863168,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2389601416064768,[0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LRL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨69667992621863168,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2389601416064768,[0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(7074237752028440,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,3024,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(7074237752028440,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(7074237752028440,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(7074237752028440,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,3024,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨34673316402973184,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28758876363894016,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨8625401271060736,[0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,3037,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 5, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,3084,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 4, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,0) .done .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,3084,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09LRL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (366,3085,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,3085,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) .done (.branch (0,3) (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)) .done)) .done)

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 4, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,3085,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (366,3211,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,3211,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (366,3211,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,3211,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,3211,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR11L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR11LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR11LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (366,3211,2,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,3211,2,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 12, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,3211,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 5, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 5, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 10, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 5, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,3248,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 10, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,3248,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (366,3248,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,3248,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,3248,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR15LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR15RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,3289,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B020
