import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0380B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (380,224,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR01L : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01LRL : native3View.lookup (380,224,4,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,224,4,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01LRR : native3View.lookup (380,224,5,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,224,5,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR01RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR01RRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR01RRL : native3View.lookup (380,224,6,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,224,6,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (380,224,7,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,224,7,0),boxR01RRR,exactR01RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (380,224,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR02LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR02RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 11, 6, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (2,0) (.branch (1,0) (.branch (1,3) .done .done) .done) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (380,224,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 6, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (380,234,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]

def boxR04LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(-4305441243766195,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5, 6, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR04RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 6, 7]⟩,(.rotate 5 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (380,234,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR05LL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR05LLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR05LLL : native3View.lookup (380,355,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,355,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR05LLR : native3View.lookup (380,355,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,355,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR05LRL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR05LRL : native3View.lookup (380,355,2,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,355,2,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 11, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done)))

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR05RLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR05RLL : native3View.lookup (380,355,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,355,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 11, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (380,355,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR06LL : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR06LLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR06LLL : native3View.lookup (380,355,4,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,355,4,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR06LLR : native3View.lookup (380,355,5,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,355,5,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR06LRL : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR06LRL : native3View.lookup (380,355,6,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,355,6,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 11, 6, 4]⟩,(.cut 2 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (380,355,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR07LL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR07LLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 6, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR07LRL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR07LRL : native3View.lookup (380,355,7,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,355,7,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (380,355,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR08LL : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR08LLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR08LLL : native3View.lookup (380,355,8,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,355,8,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 6]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR08LRL : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR08LRL : native3View.lookup (380,355,9,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,355,9,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 6]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 7 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (380,355,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR09L : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR09LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR09LLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR09LLL : native3View.lookup (380,357,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,357,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR09LLR : native3View.lookup (380,357,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,357,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR09LRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR09LRL : native3View.lookup (380,357,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,357,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 11, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (2,0) (.branch (2,3) (.branch (0,1) .done .done) .done) .done)))

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR09RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR09RLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR09RLL : native3View.lookup (380,357,3,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,357,3,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR09RLR : native3View.lookup (380,357,4,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,357,4,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (380,357,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR10L : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR10LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR10LLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR10LLL : native3View.lookup (380,357,5,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,357,5,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR10LLR : native3View.lookup (380,357,6,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,357,6,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def boxR10LRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR10LRL : native3View.lookup (380,357,7,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,357,7,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (2,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (380,357,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR11LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR11LLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 6, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR11LRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11LRL : native3View.lookup (380,357,8,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,357,8,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (380,357,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR12LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR12LLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 6]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def boxR12LRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 6]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (380,357,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def boxR13L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def boxR13LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def boxR13LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR13LLL : native3View.lookup (380,415,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,415,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def boxR13RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (380,415,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def boxR14L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def boxR14LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def boxR14LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(-1076360310941549,0)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (380,415,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR15L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR15LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

def boxR15LLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15LLL : native3View.lookup (380,429,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,429,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR15RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

def boxR15RLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15RLL : native3View.lookup (380,429,1,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,429,1,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15RLR : native3View.lookup (380,429,2,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,429,2,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (380,429,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0380B003
