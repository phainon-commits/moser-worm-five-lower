import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0268B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨66452331530355200,[0, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨5605262507572736,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (268,1313,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(8842797190035550,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(8842797190035550,10611356628042660),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨66452331530355200,[0, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨5605262507572736,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR01RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR01RRR : native3View.lookup (268,1313,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1313,0,0),boxR01RRR,exactR01RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (268,1313,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨66452331530355200,[0, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨5605262507572736,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR02RLR : native3View.lookup (268,1313,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1313,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR02RRR : native3View.lookup (268,1313,2,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1313,2,0),boxR02RRR,exactR02RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (268,1313,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR03RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (268,1489,0,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1489,0,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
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

theorem source_R03 : hybridView.lookup (268,1489,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 0]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR04RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

theorem exactR04RRL : native3View.lookup (268,1489,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1489,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 0]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (268,1489,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨39132238037718784,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7035856170853632,[9, 1, 4, 0]⟩,.terminal⟩,⟨⟨23289108108714752,[9, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨2600391720640768,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (268,1489,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨46363767099835648,[0, 9, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17352935096599296,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨8340891841492992,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (268,1540,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1540,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (268,1540,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨46363767099835648,[0, 9, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17352935096599296,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨8340891841492992,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (268,1540,1,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1540,1,0),boxR07RRR,exactR07RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (268,1540,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR08RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (268,1573,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR09RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (268,1573,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-1076360310941549,0)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR10RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

def boxR10RLL : Box := [(14148475504056880,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

theorem exactR10RLL : native3View.lookup (268,1578,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1578,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(14148475504056880,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-1076360310941549,0)]

theorem exactR10RLR : native3View.lookup (268,1578,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1578,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR10RRL : Box := [(14148475504056880,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

theorem exactR10RRL : native3View.lookup (268,1578,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1578,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(14148475504056880,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (268,1578,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done .done) .done))

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (268,1582,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-4305441243766195,0)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-4305441243766195,0)]

def boxR12LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨624470813772032,[9, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨71433123224155904,[8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-4305441243766195,0)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨624470813772032,[9, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨71433123224155904,[8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (268,1750,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-4305441243766195,0)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-4305441243766195,0)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨624470813772032,[9, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨71433123224155904,[8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-4305441243766195,0)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨624470813772032,[9, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨71433123224155904,[8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (268,1750,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR14L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def boxR14LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨31159796625554688,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨22380565010618624,[7, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨10707497834906112,[4, 7, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7809734566848512,[2, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def boxR14LRL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 4, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

theorem exactR14LRR : native3View.lookup (268,1858,0,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1858,0,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR14RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨31159796625554688,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨22380565010618624,[7, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨10707497834906112,[4, 7, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7809734566848512,[2, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR14RRL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 4, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (268,1858,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1858,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (268,1858,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨31159796625554688,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨22380565010618624,[7, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨10707497834906112,[4, 7, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7809734566848512,[2, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15LRL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,3) .done .done)

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (268,1858,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0268B003
