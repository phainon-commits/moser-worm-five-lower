import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR00LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR00LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (382,5022,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5022,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR00LRR : native3View.lookup (382,5022,3,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5022,3,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR00RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR00RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR00RRL : native3View.lookup (382,5022,4,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5022,4,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR00RRR : native3View.lookup (382,5022,5,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5022,5,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,5022,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR01LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR01LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR01LRL : native3View.lookup (382,5022,6,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5022,6,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR01RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR01RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (382,5022,7,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5022,7,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,5022,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR02LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR02LRL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR02LRL : native3View.lookup (382,5027,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5027,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR02LRR : native3View.lookup (382,5027,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5027,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR02RL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR02RRL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR02RRL : native3View.lookup (382,5027,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5027,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR02RRR : native3View.lookup (382,5027,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5027,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,5027,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR03LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR03LRL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR03LRL : native3View.lookup (382,5027,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5027,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR03LRR : native3View.lookup (382,5027,5,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5027,5,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR03RL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR03RRL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR03RRL : native3View.lookup (382,5027,6,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5027,6,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR03RRR : native3View.lookup (382,5027,7,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5027,7,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,5027,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR04LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR04LRL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR04LRL : native3View.lookup (382,5027,8,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5027,8,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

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

def boxR04R : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR04RL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR04RRL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR04RRL : native3View.lookup (382,5027,9,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5027,9,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,5027,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR05RL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR05RLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR05RLR : native3View.lookup (382,5033,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5033,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR05RRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR05RRR : native3View.lookup (382,5033,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5033,1,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,5033,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR06L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR06RL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR06RLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR06RLR : native3View.lookup (382,5033,2,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5033,2,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR06RRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR06RRR : native3View.lookup (382,5033,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5033,3,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,5033,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR07RL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR07RLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07RLR : native3View.lookup (382,5033,4,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5033,4,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR07RRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07RRR : native3View.lookup (382,5033,5,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5033,5,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,5033,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR08RL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR08RLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR08RLR : native3View.lookup (382,5033,6,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5033,6,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def boxR08RRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

theorem exactR08RRR : native3View.lookup (382,5033,7,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5033,7,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,5033,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,21757574346970226),(15069044353181679,17221764975064777),(0,5439393586742556),(0,4305441243766194)]

def boxR09L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,21757574346970226),(15069044353181679,17221764975064777),(0,5439393586742556),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨54202114318157056,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨16664796834422016,[0, 2, 1, 6, 7]⟩,.terminal⟩,⟨⟨1190682885348864,[7, 0, 2, 1, 5, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,21757574346970226),(15069044353181679,17221764975064777),(0,5439393586742556),(0,4305441243766194)]

def boxR09RL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,17221764975064777),(0,5439393586742556),(0,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨54202114318157056,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨16664796834422016,[0, 2, 1, 6, 7]⟩,.terminal⟩,⟨⟨1190682885348864,[7, 0, 2, 1, 5, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(15069044353181679,17221764975064777),(0,5439393586742556),(0,4305441243766194)]

def boxR09RRL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(15069044353181679,17221764975064777),(0,5439393586742556),(0,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨54202114318157056,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨16664796834422016,[0, 2, 1, 6, 7]⟩,.terminal⟩,⟨⟨1190682885348864,[7, 0, 2, 1, 5, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(15069044353181679,17221764975064777),(0,5439393586742556),(0,4305441243766194)]

theorem exactR09RRR : native3View.lookup (382,5034,0,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5034,0,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 1 hit with left | right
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

theorem source_R09 : hybridView.lookup (382,5034,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR10LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,10763603109415485),(0,1359848396685639),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(10763603109415485,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR10LRL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(10763603109415485,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨1088392170978304,[0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨40107851255264512,[0, 1, 11, 4]⟩,.terminal⟩,⟨⟨30861350611685120,[0, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR10LRR : native3View.lookup (382,5043,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5043,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR10RL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR10RRL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨1088392170978304,[0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨40107851255264512,[0, 1, 11, 4]⟩,.terminal⟩,⟨⟨30861350611685120,[0, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR10RRR : native3View.lookup (382,5043,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5043,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,5043,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR11LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,10763603109415485),(0,1359848396685639),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(10763603109415485,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR11LRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(10763603109415485,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨1088392170978304,[0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨40107851255264512,[0, 1, 11, 4]⟩,.terminal⟩,⟨⟨30861350611685120,[0, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (382,5043,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5043,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR11RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR11RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨1088392170978304,[0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨40107851255264512,[0, 1, 11, 4]⟩,.terminal⟩,⟨⟨30861350611685120,[0, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (382,5043,3,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5043,3,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,5043,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR12LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,5043,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,5055,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨7062025105942784,[9, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19846203673697536,[9, 1, 3, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20607897068467200,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨24541468189820416,[12, 0, 9, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,5055,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4, 7]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨7062025105942784,[9, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19846203673697536,[9, 1, 3, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20607897068467200,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨24541468189820416,[12, 0, 9, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,5055,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B046
