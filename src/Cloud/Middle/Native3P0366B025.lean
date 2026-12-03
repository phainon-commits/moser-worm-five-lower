import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 2, 10, 3, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR00LLR : native3View.lookup (366,3827,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,3827,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 2, 10, 3, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR00LRR : native3View.lookup (366,3827,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,3827,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 2, 10, 3, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,3827,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (366,4017,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,4017,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,4017,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨29470268016433408,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42587326021494528,[5, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(6799241983428195,8159090380113834),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨29470268016433408,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42587326021494528,[5, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,4171,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨23811204456330496,[7, 12, 0, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨28466897411133696,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨2775524281861376,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14870179106718976,[0, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2133788781883392,[1, 4, 7, 12, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,3) .done (.branch (1,0) (.branch (0,1) .done .done) .done)))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 1, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨23811204456330496,[7, 12, 0, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨28466897411133696,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨2775524281861376,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14870179106718976,[0, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2133788781883392,[1, 4, 7, 12, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(6799241983428195,8159090380113834),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨23811204456330496,[7, 12, 0, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨28466897411133696,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨2775524281861376,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14870179106718976,[0, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2133788781883392,[1, 4, 7, 12, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,4172,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR04LL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 10, 3, 1]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (1,3) .done .done)) .done))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,4383,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 10, 3, 1]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR05LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR05LRL : native3View.lookup (366,4383,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,4383,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR05RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 10, 3, 1]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,4383,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR06LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR06LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR06LLR : native3View.lookup (366,4385,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,4385,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 10, 3, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR06RL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR06RLL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR06RLR : native3View.lookup (366,4385,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,4385,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 10, 3, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,4385,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR07LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR07LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR07LLL : native3View.lookup (366,4385,2,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,4385,2,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 10, 3, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR07LRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 10, 3, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR07RL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR07RLL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR07RLL : native3View.lookup (366,4385,3,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,4385,3,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 10, 3, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR07RRL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 10, 3, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,4385,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR08L : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR08LL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨45138187150055424,[4, 12, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨8835808490525184,[1, 4, 7, 12, 0, 9, 2, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4472293821792000,[4, 7, 12, 0, 9, 2, 5, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8270643057931264,[12, 0, 9, 2, 5, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5340661517624064,[4, 12, 0, 9, 2, 5, 1]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) .done (.branch (0,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)))

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,4430,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR09L : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR09RL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR09RLL : Box := [(7074237752028440,9432317002704587),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR09RLR : native3View.lookup (366,4431,0,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,4431,0,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,4431,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR10L : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR10LL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR10LLL : Box := [(7074237752028440,9432317002704587),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR10LLL : native3View.lookup (366,4431,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,4431,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR10LLR : native3View.lookup (366,4431,2,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,4431,2,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,4431,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR11L : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR11LL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR11RL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR11RLL : Box := [(7074237752028440,9432317002704587),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR11RLR : native3View.lookup (366,4433,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,4433,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (366,4433,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR12RL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,4434,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR13L : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR13LL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR13LLL : Box := [(7074237752028440,9432317002704587),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR13LLR : native3View.lookup (366,4434,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,4434,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,4434,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR14L : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR14RL : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,4437,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR15L : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR15LL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR15RL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (366,4437,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B025
