import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B035
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR00LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR00LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR00LLL : native3View.lookup (366,6893,7,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6893,7,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR00LLR : native3View.lookup (366,6893,8,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6893,8,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR00LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR00LRL : native3View.lookup (366,6893,9,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6893,9,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR00LRR : native3View.lookup (366,6893,10,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6893,10,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,6893,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR01LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR01LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR01LRL : native3View.lookup (366,6894,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6894,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR01LRR : native3View.lookup (366,6894,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6894,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,6894,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR02L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR02RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR02RLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,6900,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR03LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR03LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR03LLL : native3View.lookup (366,6945,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6945,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR03LLR : native3View.lookup (366,6945,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6945,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,6945,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR04LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR04LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR04LLL : native3View.lookup (366,6945,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6945,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR04LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR04LRL : native3View.lookup (366,6945,3,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6945,3,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR04LRR : native3View.lookup (366,6945,4,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6945,4,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,6945,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR05LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 5, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(12916323731298582,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 5, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,6945,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR06L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR06LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR06LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR06LRR : native3View.lookup (366,6946,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6946,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,6946,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR07L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR07LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR07LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

theorem exactR07LLL : native3View.lookup (366,6955,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6955,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

theorem exactR07LLR : native3View.lookup (366,6955,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6955,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,6955,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR08L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,6955,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR09L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR09LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR09LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

theorem exactR09LLL : native3View.lookup (366,6955,3,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6955,3,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4, 12]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR09LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

theorem exactR09LRR : native3View.lookup (366,6955,4,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6955,4,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,6955,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR10L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR10LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 5, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,1) .done .done) .done)

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 5, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,6955,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR11L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,6972,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR12LRR : native3View.lookup (366,6972,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6972,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done))

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR12RRR : native3View.lookup (366,6972,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6972,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,6972,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR13L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR13LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR13LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR13LLL : native3View.lookup (366,6972,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6972,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(15069044353181679,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR13LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR13LRL : native3View.lookup (366,6972,3,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6972,3,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(15069044353181679,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR13RL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR13RLL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(15069044353181679,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR13RRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(15069044353181679,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,6972,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR14RLL : native3View.lookup (366,6977,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6977,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14RRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR14RRL : native3View.lookup (366,6977,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6977,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,6977,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR15L : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR15RL : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR15RLL : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨60638759565108224,[12, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨11418834472819712,[9, 1, 11, 4, 12, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (0,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,7004,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B035
