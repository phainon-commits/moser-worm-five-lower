import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B040
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨47535963777346560,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 12 true) (.cut 1 3 true (.side 0 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1343702277165056,[7, 12, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15122399196031488,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨690015291447040,[9, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1809882117253632,[7, 0, 9, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5555631378684160,[7, 0, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (334,1385,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1385,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨47535963777346560,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 12 true) (.cut 1 3 true (.side 0 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1343702277165056,[7, 12, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15122399196031488,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨690015291447040,[9, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1809882117253632,[7, 0, 9, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5555631378684160,[7, 0, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨47535963777346560,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 12 true) (.cut 1 3 true (.side 0 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1343702277165056,[7, 12, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15122399196031488,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨690015291447040,[9, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1809882117253632,[7, 0, 9, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5555631378684160,[7, 0, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,1385,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01LL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01LLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR01LLL : native3View.lookup (334,1386,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1386,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨13715541955907840,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7334477797895936,[5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24001518601085184,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27006055683038976,[8, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01LRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR01LRL : native3View.lookup (334,1386,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1386,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨13715541955907840,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7334477797895936,[5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24001518601085184,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27006055683038976,[8, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 12, 9]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (2,3) .done .done) .done) .done))

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01RRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR01RRL : native3View.lookup (334,1386,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1386,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨13715541955907840,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7334477797895936,[5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24001518601085184,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27006055683038976,[8, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,1386,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02L : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,1388,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LLL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LLL : native3View.lookup (334,1388,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LLR : native3View.lookup (334,1388,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRL : native3View.lookup (334,1388,2,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,2,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (334,1388,3,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,3,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,1388,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04LLL : native3View.lookup (334,1388,4,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,4,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (334,1388,5,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,5,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04LRL : native3View.lookup (334,1388,6,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,6,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (334,1388,7,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,7,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RLL : native3View.lookup (334,1388,8,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,8,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (334,1388,9,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,9,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (334,1388,10,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,10,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,1388,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05LLL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05LLL : native3View.lookup (334,1388,11,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,11,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05LLR : native3View.lookup (334,1388,12,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,12,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05LRL : native3View.lookup (334,1388,13,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,13,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05LRR : native3View.lookup (334,1388,14,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,14,0),boxR05LRR,exactR05LRR,hit⟩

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

def boxR05R : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (334,1388,15,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,15,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (334,1388,16,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1388,16,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,1388,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (334,1409,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1409,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (334,1409,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1409,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (334,1409,2,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1409,2,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (334,1409,3,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1409,3,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (334,1409,4,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1409,4,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,1409,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) (.branch (2,1) .done (.branch (1,1) .done .done)) .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,1409,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,1409,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,1409,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,1413,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,1413,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,1) (.branch (2,3) .done .done) .done) .done)) .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,1413,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,1413,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14LLL : native3View.lookup (334,1413,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1413,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,1413,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LLL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15LLR : native3View.lookup (334,1454,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1454,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨64073510534501632,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨592600497951744,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7391483005474560,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RLL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨64073510534501632,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨592600497951744,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7391483005474560,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,1454,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B040
