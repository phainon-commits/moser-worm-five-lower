import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B112
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,3) (.branch (1,0) .done .done) .done))) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def boxR00RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,1359848396685639),(5381801554707742,6458161865649291)]

def boxR00RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,1359848396685639),(5381801554707742,6458161865649291)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,1359848396685639),(5381801554707742,6458161865649291)]

theorem exactR00RLR : native3View.lookup (382,14786,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14786,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (382,14786,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR01RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR01RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR01RLL : native3View.lookup (382,14794,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14794,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR01RLR : native3View.lookup (382,14794,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14794,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR01RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR01RRL : native3View.lookup (382,14794,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14794,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR01RRR : native3View.lookup (382,14794,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14794,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,14794,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR02LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR02LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR02LLL : native3View.lookup (382,14794,4,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14794,4,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR02RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR02RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR02RLL : native3View.lookup (382,14794,5,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14794,5,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR02RLR : native3View.lookup (382,14794,6,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14794,6,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (382,14794,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR03L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR03RL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR03RRL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR03RRL : native3View.lookup (382,14794,7,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14794,7,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (382,14794,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR04L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR04RL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def boxR04RLL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR04RLL : native3View.lookup (382,14794,9,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14794,9,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(15069044353181679,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 5, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,14794,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def boxR05LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,14797,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR06L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR06RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR06RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

theorem exactR06RLR : native3View.lookup (382,14804,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14804,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,14804,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR07LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,14804,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR08LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR08LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

theorem exactR08LLL : native3View.lookup (382,14804,1,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14804,1,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

theorem exactR08LLR : native3View.lookup (382,14804,2,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14804,2,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR08RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

theorem exactR08RLL : native3View.lookup (382,14804,3,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14804,3,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

theorem exactR08RLR : native3View.lookup (382,14804,4,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14804,4,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,14804,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR09LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR09LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

theorem exactR09LLL : native3View.lookup (382,14804,5,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14804,5,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR09LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

theorem exactR09LRL : native3View.lookup (382,14804,6,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14804,6,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

theorem exactR09LRR : native3View.lookup (382,14804,7,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14804,7,0),boxR09LRR,exactR09LRR,hit⟩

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

def boxR09R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,14804,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR10L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR10LL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR10LLL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR10LLL : native3View.lookup (382,14830,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14830,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR10RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 5, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR10RRL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR10RRL : native3View.lookup (382,14830,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14830,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR10RRR : native3View.lookup (382,14830,2,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14830,2,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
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

theorem source_R10 : hybridView.lookup (382,14830,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR11L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR11LL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 5, 11, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 5, 6, 4, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,14830,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,5381801554707742)]

def boxR12L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,5381801554707742)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,5381801554707742)]

def boxR12RL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,1359848396685639),(4305441243766194,5381801554707742)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,1359848396685639),(4305441243766194,5381801554707742)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (382,14848,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,5381801554707742)]

def boxR13L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,5381801554707742)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,5381801554707742)]

def boxR13RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,1359848396685639),(4305441243766194,5381801554707742)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,1359848396685639),(4305441243766194,5381801554707742)]

def boxR13RRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,1359848396685639),(4305441243766194,5381801554707742)]

theorem exactR13RRL : native3View.lookup (382,14848,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14848,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,1359848396685639),(4305441243766194,5381801554707742)]

theorem exactR13RRR : native3View.lookup (382,14848,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14848,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,14848,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def boxR14L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,14851,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def boxR15L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def boxR15LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,1359848396685639),(5381801554707742,6458161865649291)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def boxR15LRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def boxR15RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,1359848396685639),(5381801554707742,6458161865649291)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,1359848396685639),(5381801554707742,6458161865649291)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (382,14851,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B112
