import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0380B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR00LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (380,1661,4,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1661,4,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR00LRR : native3View.lookup (380,1661,5,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1661,5,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 5, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,1) .done .done) .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (380,1661,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 3, 1, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR01RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (380,1662,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1662,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (380,1662,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1662,1,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (380,1662,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR02RRL : native3View.lookup (380,1662,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1662,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (380,1662,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1662,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (380,1662,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR03LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR03LRL : native3View.lookup (380,1662,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1662,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (380,1662,5,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1662,5,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 5, 3, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (380,1662,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR04LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR04LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (380,1662,6,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1662,6,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (380,1662,7,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1662,7,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 6, 4]⟩,(.cut 4 7 true (.side 3 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (380,1662,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (380,1662,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]

def boxR06LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR06LLL : native3View.lookup (380,1662,8,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1662,8,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR06LLR : native3View.lookup (380,1662,9,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1662,9,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (380,1662,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def boxR07RRL : Box := [(4716158501352293,9432317002704587),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (380,1666,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1666,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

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

theorem source_R07 : hybridView.lookup (380,1666,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done)))) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]

def boxR08RLL : Box := [(4716158501352293,9432317002704587),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR08RLL : native3View.lookup (380,1666,1,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1666,1,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (380,1666,2,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1666,2,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (380,1666,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4, 6, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 4, 6, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5, 6, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (380,1666,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (380,1666,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 5, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) (.branch (2,1) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)) .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (380,1666,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR12RLR : native3View.lookup (380,1681,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1681,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 6, 4]⟩,.terminal⟩] .done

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

theorem source_R12 : hybridView.lookup (380,1681,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR13L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR13LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR13LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR13LLR : native3View.lookup (380,1681,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1681,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (380,1681,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR14L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 11, 4, 6, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR14RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 11, 4, 6, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 11, 6, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R14 : hybridView.lookup (380,1689,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR15L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR15RL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 11, 4, 6, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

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

theorem source_R15 : hybridView.lookup (380,1689,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0380B009
