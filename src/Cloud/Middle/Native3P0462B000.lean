import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0462B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 4, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR00RL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 9, 4, 7, 10, 11]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR00RRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR00RRL : native3View.lookup (462,53,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR00RRR : native3View.lookup (462,53,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,1,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (462,53,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 4, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR01RL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done))

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR01RRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR01RRL : native3View.lookup (462,53,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR01RRR : native3View.lookup (462,53,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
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

theorem source_R01 : hybridView.lookup (462,53,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 12, 1, 9, 4, 7, 10, 11]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (462,53,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR03L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR03RL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR03RLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR03RLL : native3View.lookup (462,53,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR03RLR : native3View.lookup (462,53,5,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,5,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR03RRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR03RRL : native3View.lookup (462,53,6,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,6,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR03RRR : native3View.lookup (462,53,7,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,7,0),boxR03RRR,exactR03RRR,hit⟩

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

theorem source_R03 : hybridView.lookup (462,53,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR04L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR04LL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR04LLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR04LLL : native3View.lookup (462,53,8,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,8,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR04LLR : native3View.lookup (462,53,9,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,9,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR04LRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR04LRL : native3View.lookup (462,53,10,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,10,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR04LRR : native3View.lookup (462,53,11,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,11,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 12, 1, 6, 4, 7, 10, 11]⟩,(.cut 4 9 true (.side 6 true) (.cut 0 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (462,53,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR05L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 4, 7, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 12, 1, 6, 7, 11]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (462,53,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR06L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR06LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR06LLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR06LLL : native3View.lookup (462,53,12,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,12,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR06LLR : native3View.lookup (462,53,13,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,13,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR06LRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR06LRL : native3View.lookup (462,53,14,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,14,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR06LRR : native3View.lookup (462,53,15,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(462,53,15,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 12, 1, 6, 7, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (462,53,6,0) = some boxR06 := by native_decide
end FifthStrict.CloudMiddle.Native3P0462B000
