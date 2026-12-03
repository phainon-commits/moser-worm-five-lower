import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR00L : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (1,1) .done .done) .done)) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,6735,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR01L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR01RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR01RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR01RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR01RRR : native3View.lookup (366,6755,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6755,0,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (366,6755,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,3) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (366,6802,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03LLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR03LLL : native3View.lookup (366,6802,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6802,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR03LLR : native3View.lookup (366,6802,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6802,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (366,6802,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨23795050130310656,[0, 9, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨14749834024314880,[0, 9, 2, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨33512709883302400,[0, 9, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR04RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR04RLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

theorem exactR04RLL : native3View.lookup (366,6822,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6822,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

theorem exactR04RLR : native3View.lookup (366,6822,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6822,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR04RRL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

theorem exactR04RRL : native3View.lookup (366,6822,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6822,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

theorem exactR04RRR : native3View.lookup (366,6822,3,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6822,3,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,6822,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(127336279536511924,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(127336279536511924,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨24224252189635584,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨47833341848292352,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,7074237752028440),(127336279536511924,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR05RLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

theorem exactR05RLL : native3View.lookup (366,6844,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6844,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

theorem exactR05RLR : native3View.lookup (366,6844,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6844,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR05RRL : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

theorem exactR05RRL : native3View.lookup (366,6844,2,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6844,2,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

theorem exactR05RRR : native3View.lookup (366,6844,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6844,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,6844,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,24759832132099540),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,24759832132099540),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(21222713256085320,24759832132099540),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(21222713256085320,24759832132099540),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR06LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(21222713256085320,24759832132099540),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

theorem exactR06LRL : native3View.lookup (366,6849,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6849,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(21222713256085320,24759832132099540),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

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

def boxR06R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,24759832132099540),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,6849,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(21222713256085320,24759832132099540),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(21222713256085320,24759832132099540),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

theorem exactR07LLL : native3View.lookup (366,6849,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6849,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(21222713256085320,24759832132099540),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,6849,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(15917034942063990,17685594380071100),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(5381801554707742,6458161865649291)]

def boxR08L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(15917034942063990,17685594380071100),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(5381801554707742,6458161865649291)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(15917034942063990,17685594380071100),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(5381801554707742,6458161865649291)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,6885,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR09L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR09LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR09LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR09LRL : native3View.lookup (366,6890,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6890,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR09LRR : native3View.lookup (366,6890,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6890,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,6890,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR10L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR10LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR10LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR10LRL : native3View.lookup (366,6890,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6890,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR10LRR : native3View.lookup (366,6890,3,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6890,3,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,6890,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,6890,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR12LRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR12LRR : native3View.lookup (366,6890,4,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6890,4,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(12238635570170752,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,6890,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR13L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR13LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR13LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done (.branch (1,3) .done .done)) .done))) .done))

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 4, 7, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) (.branch (1,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,6893,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR14L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR14LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR14LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR14LLL : native3View.lookup (366,6893,3,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6893,3,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR14LLR : native3View.lookup (366,6893,4,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6893,4,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) (.branch (0,1) (.branch (1,3) .done .done) .done) .done) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,6893,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR15L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR15LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR15LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR15LRL : native3View.lookup (366,6893,5,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6893,5,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR15LRR : native3View.lookup (366,6893,6,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6893,6,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,6893,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B034
