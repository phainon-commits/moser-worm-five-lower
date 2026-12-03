import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B105
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR00LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,13110,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR01LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR01LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

theorem exactR01LLL : native3View.lookup (382,13113,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13113,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR01LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

theorem exactR01LRL : native3View.lookup (382,13113,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13113,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

theorem exactR01LRR : native3View.lookup (382,13113,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13113,2,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,13113,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def boxR02RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def boxR02RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

theorem exactR02RLL : native3View.lookup (382,13153,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13153,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def boxR02RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

theorem exactR02RRL : native3View.lookup (382,13153,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13153,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,13153,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def boxR03LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def boxR03LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def boxR03RLL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,13153,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(20397725950284586,21077650148627406),(8610882487532388,9687242798473936),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR04L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(20397725950284586,21077650148627406),(8610882487532388,9687242798473936),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR04LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(20397725950284586,21077650148627406),(8610882487532388,9687242798473936),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(20397725950284586,21077650148627406),(8610882487532388,9687242798473936),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(20397725950284586,21077650148627406),(8610882487532388,9687242798473936),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,13205,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR05LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR05RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR05RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,13211,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR06LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR06LLL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done)) .done)))

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR06RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR06RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR06RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,13211,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR07L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,3) (.branch (2,1) (.branch (0,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done) .done) .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,13239,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR08L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR08LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR08LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

theorem exactR08LLL : native3View.lookup (382,13239,3,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13239,3,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

theorem exactR08LLR : native3View.lookup (382,13239,4,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13239,4,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR08LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

theorem exactR08LRL : native3View.lookup (382,13239,5,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13239,5,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

theorem exactR08LRR : native3View.lookup (382,13239,6,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13239,6,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,13239,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR09L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,13239,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR10L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR10RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR10RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR10RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

theorem exactR10RRL : native3View.lookup (382,13242,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13242,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,13242,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR11L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,13242,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR12RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR12RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR12RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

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

theorem source_R12 : hybridView.lookup (382,13375,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR13LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR13LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR13LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 4]⟩,.terminal⟩] .done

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

def boxR13R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,13375,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def boxR14L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def boxR14RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def boxR14RLL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

theorem exactR14RLL : native3View.lookup (382,13446,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13446,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R14 : hybridView.lookup (382,13446,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def boxR15L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def boxR15RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def boxR15RLL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (2,0) (.branch (1,3) .done .done) .done))) .done)

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (382,13446,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B105
