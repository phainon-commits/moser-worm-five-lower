import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B111
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR00RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR00RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done)) .done)

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR00RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,7534522176590839)]

theorem exactR00RRL : native3View.lookup (382,14767,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14767,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

theorem exactR00RRR : native3View.lookup (382,14767,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14767,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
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

theorem source_R00 : hybridView.lookup (382,14767,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR01L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR01LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR01LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR01RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR01RLL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (382,14767,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR02LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR02LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

theorem exactR02LLR : native3View.lookup (382,14767,2,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14767,2,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,14767,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR03L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR03LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR03LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

theorem exactR03LRR : native3View.lookup (382,14772,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14772,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,14772,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR04L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR04LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR04LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

theorem exactR04LLL : native3View.lookup (382,14772,1,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14772,1,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

theorem exactR04LLR : native3View.lookup (382,14772,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14772,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR04LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

theorem exactR04LRL : native3View.lookup (382,14772,3,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14772,3,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

theorem exactR04LRR : native3View.lookup (382,14772,4,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14772,4,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,14772,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR05L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR05LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR05LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR05LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR05LRR : native3View.lookup (382,14773,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,14773,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR06L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR06LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR06LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR06LLL : native3View.lookup (382,14773,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR06LLR : native3View.lookup (382,14773,2,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,2,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR06LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR06LRL : native3View.lookup (382,14773,3,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,3,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR06LRR : native3View.lookup (382,14773,4,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,4,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,14773,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR07L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR07LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR07LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR07LLR : native3View.lookup (382,14773,5,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,5,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR07LRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR07LRR : native3View.lookup (382,14773,6,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,6,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR07RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR07RRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR07RRL : native3View.lookup (382,14773,7,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,7,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR07RRR : native3View.lookup (382,14773,8,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,8,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,14773,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR08L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR08LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR08LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR08LLL : native3View.lookup (382,14773,9,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,9,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done))

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done))

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR08RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR08RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR08RLL : native3View.lookup (382,14773,10,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,10,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR08RRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR08RRL : native3View.lookup (382,14773,11,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,11,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR08RRR : native3View.lookup (382,14773,12,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14773,12,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,14773,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR09LLR : native3View.lookup (382,14774,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14774,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,14774,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR10LLL : native3View.lookup (382,14774,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14774,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR10LLR : native3View.lookup (382,14774,2,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14774,2,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR10RLL : native3View.lookup (382,14774,3,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14774,3,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,1) (.branch (2,0) .done .done) .done) .done))

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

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

theorem source_R10 : hybridView.lookup (382,14774,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR11RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR11RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,1359848396685639),(4305441243766194,6458161865649291)]

theorem exactR11RLL : native3View.lookup (382,14783,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14783,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

theorem exactR11RLR : native3View.lookup (382,14783,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14783,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR11RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,1359848396685639),(4305441243766194,6458161865649291)]

theorem exactR11RRL : native3View.lookup (382,14783,2,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14783,2,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

theorem exactR11RRR : native3View.lookup (382,14783,3,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14783,3,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,14783,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR12LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 6, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))) .done)

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR12RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR12RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(0,1359848396685639),(4305441243766194,6458161865649291)]

theorem exactR12RLL : native3View.lookup (382,14783,4,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14783,4,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

theorem exactR12RLR : native3View.lookup (382,14783,5,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14783,5,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (382,14783,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR13L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) (.branch (0,1) .done .done) .done)) .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR13RL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR13RLL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,1359848396685639),(4305441243766194,6458161865649291)]

theorem exactR13RLL : native3View.lookup (382,14783,6,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14783,6,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR13RRL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(0,1359848396685639),(4305441243766194,6458161865649291)]

theorem exactR13RRL : native3View.lookup (382,14783,7,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14783,7,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (382,14783,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR14L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR14LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR14LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

theorem exactR14LLR : native3View.lookup (382,14783,8,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14783,8,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 6, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR14RL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR14RLL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

theorem exactR14RLR : native3View.lookup (382,14783,9,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14783,9,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 5, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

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

theorem source_R14 : hybridView.lookup (382,14783,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR15L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR15LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)) .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 5, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR15RL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def boxR15RLL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,1359848396685639),(4305441243766194,6458161865649291)]

theorem exactR15RLL : native3View.lookup (382,14783,10,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,14783,10,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(15069044353181679,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 5, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,14783,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B111
