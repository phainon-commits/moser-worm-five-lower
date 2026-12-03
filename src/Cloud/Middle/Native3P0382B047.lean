import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B047
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 3, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (382,5059,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5059,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 11, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,3) (.branch (1,3) (.branch (0,0) (.branch (1,1) .done (.branch (2,0) (.branch (0,1) (.branch (2,1) .done .done) .done) .done)) .done) .done) .done))

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,5059,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4, 7]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 3, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (382,5059,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5059,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 11, 4, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (382,5059,2,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5059,2,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (382,5059,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,10763603109415485),(0,1359848396685639),(0,4305441243766194)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(10763603109415485,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR02LLR : native3View.lookup (382,5072,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5072,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,4305441243766194)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR02LRR : native3View.lookup (382,5072,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5072,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,10763603109415485),(0,1359848396685639),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(10763603109415485,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (382,5072,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5072,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR02RRR : native3View.lookup (382,5072,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5072,3,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (382,5072,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR03RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4]⟩,.terminal⟩] .done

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

theorem source_R03 : hybridView.lookup (382,5072,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR04LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR04LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,10763603109415485),(0,1359848396685639),(0,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,2719696793371278),(10763603109415485,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR04LLR : native3View.lookup (382,5072,4,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5072,4,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,5072,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨28346729224354560,[0, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨43509403981605120,[0, 1, 11, 4]⟩,.terminal⟩,⟨⟨201460831968256,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR05LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR05LRR : native3View.lookup (382,5086,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5086,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨28346729224354560,[0, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨43509403981605120,[0, 1, 11, 4]⟩,.terminal⟩,⟨⟨201460831968256,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR05RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR05RRL : native3View.lookup (382,5086,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5086,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR05RRR : native3View.lookup (382,5086,2,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5086,2,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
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

theorem source_R05 : hybridView.lookup (382,5086,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨28346729224354560,[0, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨43509403981605120,[0, 1, 11, 4]⟩,.terminal⟩,⟨⟨201460831968256,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR06LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR06LRL : native3View.lookup (382,5086,3,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5086,3,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨28346729224354560,[0, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨43509403981605120,[0, 1, 11, 4]⟩,.terminal⟩,⟨⟨201460831968256,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR06RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR06RRL : native3View.lookup (382,5086,4,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5086,4,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR06RRR : native3View.lookup (382,5086,5,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5086,5,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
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

theorem source_R06 : hybridView.lookup (382,5086,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨28346729224354560,[0, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨43509403981605120,[0, 1, 11, 4]⟩,.terminal⟩,⟨⟨201460831968256,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR07RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,2719696793371278),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR07RRR : native3View.lookup (382,5086,6,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5086,6,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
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

theorem source_R07 : hybridView.lookup (382,5086,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨28346729224354560,[0, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨43509403981605120,[0, 1, 11, 4]⟩,.terminal⟩,⟨⟨201460831968256,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR08LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR08LRL : native3View.lookup (382,5086,7,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5086,7,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,5086,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨28346729224354560,[0, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨43509403981605120,[0, 1, 11, 4]⟩,.terminal⟩,⟨⟨201460831968256,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR09RRL : native3View.lookup (382,5086,8,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5086,8,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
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

theorem source_R09 : hybridView.lookup (382,5086,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR10RLR : native3View.lookup (382,5093,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5093,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 11, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,3) .done .done))

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,5093,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11LLL : native3View.lookup (382,5093,1,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5093,1,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11LLR : native3View.lookup (382,5093,2,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5093,2,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11LRL : native3View.lookup (382,5093,3,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5093,3,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (382,5093,4,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5093,4,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11RLL : native3View.lookup (382,5093,5,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5093,5,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(12916323731298582,13992684042240130),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (382,5093,6,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5093,6,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (382,5093,7,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5093,7,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (382,5093,8,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5093,8,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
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

theorem source_R11 : hybridView.lookup (382,5093,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(0,2719696793371278),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR12LLR : native3View.lookup (382,5093,9,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5093,9,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(0,2719696793371278),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (382,5093,10,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5093,10,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(12916323731298582,13992684042240130),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,5093,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,5381801554707742)]

def boxR13L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,5381801554707742)]

def boxR13LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR13LLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742)]

def boxR13LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (0,3) (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done) .done))

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,5381801554707742)]

def boxR13RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742)]

def boxR13RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742)]

theorem exactR13RRL : native3View.lookup (382,5113,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5113,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(0,1359848396685639),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,5113,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,5381801554707742)]

def boxR14L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,5381801554707742)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,5381801554707742)]

def boxR14RL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,5381801554707742)]

def boxR14RLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

theorem exactR14RLL : native3View.lookup (382,5120,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5120,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨6605029839097344,[11, 4, 12, 0, 2, 3, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨63271585947091968,[12, 0, 2, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2180978251738624,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (0,0) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)) .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,5381801554707742)]

def boxR14RRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

theorem exactR14RRL : native3View.lookup (382,5120,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,5120,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨6605029839097344,[11, 4, 12, 0, 2, 3, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨63271585947091968,[12, 0, 2, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2180978251738624,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (0,0) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)) .done)

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (382,5120,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,5381801554707742)]

def boxR15L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,5381801554707742)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,0) .done .done) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,5381801554707742)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (0,1) .done (.branch (2,1) (.branch (2,0) .done (.branch (0,3) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)) .done)) .done) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,5120,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B047
