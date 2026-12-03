import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B113
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def boxR00L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def boxR00RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def boxR00RRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

theorem exactR00RRR : native3View.lookup (382,14857,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14857,0,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,14857,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def boxR01L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def boxR01LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,14857,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def boxR02L : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def boxR02LL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def boxR02LLL : Box := [(0,2358079250676146),(134410517288540364,137947636164554584),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 5, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(0,2358079250676146),(137947636164554584,141484755040568805),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 5, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,19037877553598947),(15069044353181679,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 5, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(19037877553598947,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 5, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,14859,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def boxR03L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,14861,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def boxR04L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def boxR04LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def boxR04LRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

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

def boxR04R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def boxR04RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,0) (.branch (1,1) (.branch (0,0) .done .done) .done) .done) .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,14861,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def boxR05L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def boxR05LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,14861,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def boxR06L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def boxR06LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def boxR06LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

theorem exactR06LLL : native3View.lookup (382,14910,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14910,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def boxR06LRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def boxR06RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def boxR06RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

theorem exactR06RLL : native3View.lookup (382,14910,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14910,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,14910,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def boxR07L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def boxR07LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def boxR07LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,14910,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(3399620991714097,4079545190056917),(4305441243766194,5381801554707742)]

def boxR08L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(3399620991714097,4079545190056917),(4305441243766194,5381801554707742)]

def boxR08LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(3399620991714097,4079545190056917),(4305441243766194,5381801554707742)]

def boxR08LLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(3399620991714097,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(3399620991714097,4079545190056917),(4305441243766194,5381801554707742)]

theorem exactR08LLR : native3View.lookup (382,14924,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14924,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(3399620991714097,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(3399620991714097,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,14924,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def boxR09RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def boxR09RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

theorem exactR09RLL : native3View.lookup (382,14931,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14931,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,14931,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def boxR10LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def boxR10LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done .done) .done)

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def boxR10LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def boxR10RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def boxR10RLL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,14931,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(4305441243766194,5381801554707742)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,3399620991714097),(4305441243766194,5381801554707742)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,3399620991714097),(4305441243766194,5381801554707742)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (0,3) (.branch (1,1) .done .done) .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,14932,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(4305441243766194,5381801554707742)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,3399620991714097),(4305441243766194,5381801554707742)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(2719696793371278,3399620991714097),(4305441243766194,5381801554707742)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,14932,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def boxR13RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def boxR13RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def boxR13RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

theorem exactR13RRL : native3View.lookup (382,14961,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14961,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (2,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)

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

theorem source_R13 : hybridView.lookup (382,14961,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def boxR14L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def boxR14LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def boxR14LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (2,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def boxR14RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def boxR14RLL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,14961,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]

def boxR15L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]

def boxR15LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]

def boxR15LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]

def boxR15LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]

theorem exactR15LRL : native3View.lookup (382,14975,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14975,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]

theorem exactR15LRR : native3View.lookup (382,14975,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14975,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,14975,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B113
