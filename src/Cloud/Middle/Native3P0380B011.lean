import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0380B011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR00L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR00RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR00RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR00RLL : native3View.lookup (380,2040,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2040,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR00RLR : native3View.lookup (380,2040,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2040,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR00RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR00RRR : native3View.lookup (380,2040,2,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2040,2,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (380,2040,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR01L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR01RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR01RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR01RLL : native3View.lookup (380,2040,3,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2040,3,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR01RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (380,2040,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR02L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR02RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR02RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR02RLL : native3View.lookup (380,2080,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2080,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR02RLR : native3View.lookup (380,2080,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2080,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR02RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR02RRL : native3View.lookup (380,2080,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2080,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR02RRR : native3View.lookup (380,2080,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2080,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (380,2080,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR03L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR03RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR03RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR03RLL : native3View.lookup (380,2080,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2080,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR03RLR : native3View.lookup (380,2080,5,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2080,5,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR03RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR03RRL : native3View.lookup (380,2080,6,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2080,6,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (380,2080,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR04L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR04RLL : native3View.lookup (380,2080,7,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2080,7,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (380,2080,8,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2080,8,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (380,2080,9,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2080,9,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (380,2080,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR05L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR05RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR05RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR05RLL : native3View.lookup (380,2084,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2084,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR05RLR : native3View.lookup (380,2084,5,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2084,5,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR05RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR05RRL : native3View.lookup (380,2084,6,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2084,6,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (380,2084,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR06RLL : native3View.lookup (380,2084,7,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2084,7,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR06RLR : native3View.lookup (380,2084,8,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2084,8,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR06RRR : native3View.lookup (380,2084,9,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2084,9,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (380,2084,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR07L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR07RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR07RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR07RLL : native3View.lookup (380,2090,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2090,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR07RLR : native3View.lookup (380,2090,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2090,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR07RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,0) .done .done) .done)

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR07RRR : native3View.lookup (380,2090,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2090,2,0),boxR07RRR,exactR07RRR,hit⟩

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

theorem source_R07 : hybridView.lookup (380,2090,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR08L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR08RLL : native3View.lookup (380,2090,3,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2090,3,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (380,2090,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def boxR09L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨41999454839258880,[10, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30058139198669056,[4, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (380,2092,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,1359848396685639),(-1076360310941549,0)]

def boxR10L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def boxR10LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 4, 7]⟩,.terminal⟩] (.branch (0,0) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def boxR10LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (380,2093,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,1359848396685639),(-1076360310941549,0)]

def boxR11L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def boxR11LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (380,2093,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,1359848396685639),(-1076360310941549,0)]

def boxR12L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def boxR12LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def boxR12LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (2,1) .done .done)) .done)

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (380,2093,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(3537118876014220,5305678314021330),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR13L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR13LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR13LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR13LLL : native3View.lookup (380,2096,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2096,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR13LRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR13LRL : native3View.lookup (380,2096,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2096,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR13LRR : native3View.lookup (380,2096,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2096,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR13RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR13RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR13RRL : native3View.lookup (380,2096,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2096,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR13RRR : native3View.lookup (380,2096,4,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2096,4,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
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

theorem source_R13 : hybridView.lookup (380,2096,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR14L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(0,4305441243766194),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR14RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR14RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14RLL : native3View.lookup (380,2113,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2113,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14RLR : native3View.lookup (380,2113,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2113,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR14RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (380,2113,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2113,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (380,2113,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR15L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(0,4305441243766194),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR15RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR15RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15RLL : native3View.lookup (380,2113,3,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2113,3,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15RLR : native3View.lookup (380,2113,4,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2113,4,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR15RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15RRL : native3View.lookup (380,2113,5,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2113,5,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15RRR : native3View.lookup (380,2113,6,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,2113,6,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (380,2113,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0380B011
