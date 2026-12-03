import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,148,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR01L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR01RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR01RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (382,149,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,149,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR01RLR : native3View.lookup (382,149,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,149,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR01RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (382,149,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,149,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR01RRR : native3View.lookup (382,149,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,149,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,149,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR02LLR : native3View.lookup (382,149,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,149,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (1,1) .done .done) .done)

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR02LRR : native3View.lookup (382,149,5,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,149,5,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02RLL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR02RLL : native3View.lookup (382,149,6,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,149,6,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (382,149,7,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,149,7,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02RRL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR02RRR : native3View.lookup (382,149,8,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,149,8,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,149,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,149,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR04RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR04RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (382,150,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,150,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(19037877553598947,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR04RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR04RRL : native3View.lookup (382,150,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,150,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,150,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR05LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR05LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR05LLL : native3View.lookup (382,150,2,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,150,2,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(19037877553598947,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR05LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR05LRL : native3View.lookup (382,150,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,150,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR05RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR05RLL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR05RLL : native3View.lookup (382,150,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,150,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(19037877553598947,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR05RRL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR05RRL : native3View.lookup (382,150,5,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,150,5,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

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

theorem source_R05 : hybridView.lookup (382,150,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR06LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR06LLL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,13598483966856391),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR06LLL : native3View.lookup (382,159,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,159,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(13598483966856391,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR06LLR : native3View.lookup (382,159,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,159,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR06LRL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,0) (.branch (1,3) .done (.branch (2,1) .done .done)) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR06RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR06RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨64655266520474624,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨7072942678939392,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨329384838513920,[0, 8, 1, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) (.branch (1,0) (.branch (1,1) (.branch (0,0) .done .done) .done) .done) .done))

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR06RLR : native3View.lookup (382,159,2,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,159,2,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR06RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨64655266520474624,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨7072942678939392,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨329384838513920,[0, 8, 1, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) (.branch (1,0) (.branch (1,1) (.branch (0,0) .done .done) .done) .done) .done))

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR06RRR : native3View.lookup (382,159,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,159,3,0),boxR06RRR,exactR06RRR,hit⟩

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

theorem source_R06 : hybridView.lookup (382,159,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR07LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR07LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07LLL : native3View.lookup (382,159,4,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,159,4,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07LLR : native3View.lookup (382,159,5,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,159,5,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR07LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07LRL : native3View.lookup (382,159,6,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,159,6,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07LRR : native3View.lookup (382,159,7,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,159,7,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR07RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR07RLL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,0) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07RLR : native3View.lookup (382,159,8,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,159,8,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR07RRL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07RRR : native3View.lookup (382,159,9,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,159,9,0),boxR07RRR,exactR07RRR,hit⟩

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

theorem source_R07 : hybridView.lookup (382,159,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR08L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR08LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR08RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR08RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR08RLL : native3View.lookup (382,160,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,160,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(19037877553598947,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR08RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR08RRL : native3View.lookup (382,160,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,160,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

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

theorem source_R08 : hybridView.lookup (382,160,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR09LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR09LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR09LLL : native3View.lookup (382,160,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,160,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(19037877553598947,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR09LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR09LRL : native3View.lookup (382,160,3,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,160,3,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR09RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR09RLL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR09RLL : native3View.lookup (382,160,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,160,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(19037877553598947,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR09RRL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR09RRL : native3View.lookup (382,160,5,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,160,5,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,160,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,160,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR11L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨13242092648230144,[4, 7, 0, 8, 2, 5, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12385587006082048,[5, 1, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨25383741154582784,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨21046173229032960,[2, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,0) (.branch (1,3) (.branch (1,2) (.branch (1,0) .done .done) .done) .done) .done))

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR11RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR11RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (382,173,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,173,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR11RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR11RRL : native3View.lookup (382,173,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,173,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) .done (.branch (1,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)) .done)

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,173,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨13242092648230144,[4, 7, 0, 8, 2, 5, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12385587006082048,[5, 1, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨25383741154582784,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨21046173229032960,[2, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,0) (.branch (1,3) (.branch (1,2) (.branch (1,0) .done .done) .done) .done) .done))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR12RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (382,173,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,173,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,173,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,4305441243766194)]

def boxR13LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def boxR13LLL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (382,182,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,182,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) .done .done) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,182,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def boxR14LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,3537118876014220),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def boxR14LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,3537118876014220),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,1359848396685639),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 8, 5, 3, 1]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,3537118876014220),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14LLR : native3View.lookup (382,186,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,186,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def boxR14LRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,1359848396685639),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 8, 5, 3, 1]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14LRR : native3View.lookup (382,186,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,186,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,186,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,4305441243766194)]

def boxR15L : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def boxR15LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def boxR15LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,1359848396685639),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (382,189,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,189,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (382,189,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,189,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def boxR15LRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,1359848396685639),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LRL : native3View.lookup (382,189,2,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,189,2,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (382,189,3,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,189,3,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,189,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B002
