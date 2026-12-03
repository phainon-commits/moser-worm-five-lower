import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0894B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (0,3) (.branch (2,0) .done .done) .done)))) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (894,2666,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (894,2666,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR02LL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR02RL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (894,2671,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR03LL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (894,2671,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR04LL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (894,2671,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR05LLL : Box := [(4716158501352293,9432317002704587),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done (.branch (2,1) .done (.branch (0,0) .done .done))) .done)) .done)) .done)

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR05LLR : native3View.lookup (894,2824,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2824,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR05RLL : Box := [(4716158501352293,9432317002704587),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR05RLL : native3View.lookup (894,2824,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2824,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR05RLR : native3View.lookup (894,2824,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2824,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (894,2824,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR06LLL : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR06LLL : native3View.lookup (894,2824,3,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2824,3,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR06RLL : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR06RLL : native3View.lookup (894,2824,4,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2824,4,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (1,3) (.branch (2,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)) .done) .done) .done))

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (894,2824,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) (.branch (2,3) (.branch (1,1) (.branch (2,1) .done .done) .done) .done) .done))

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 3, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR07LRL : Box := [(4716158501352293,9432317002704587),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR07LRR : native3View.lookup (894,2824,5,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2824,5,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (894,2824,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 3, 1, 11, 8, 4]⟩,(.cut 3 7 true (.side 3 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR08LRL : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR08LRL : native3View.lookup (894,2824,6,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2824,6,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (894,2824,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,4716158501352293),(382008838609535774,389083076361564214),(0,3537118876014220),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(0,4716158501352293),(382008838609535774,389083076361564214),(0,3537118876014220),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

theorem exactR09RLL : native3View.lookup (894,2892,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2892,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,4716158501352293),(382008838609535774,389083076361564214),(0,3537118876014220),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

theorem exactR09RLR : native3View.lookup (894,2892,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2892,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,4716158501352293),(389083076361564214,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,4716158501352293),(389083076361564214,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,4716158501352293),(389083076361564214,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (894,2892,2,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2892,2,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (894,2892,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(6799241983428195,8159090380113834),(0,2152720621883097)]

def boxR10L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777),(6799241983428195,8159090380113834),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 11, 4, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (894,2915,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(6799241983428195,8159090380113834),(0,2152720621883097)]

def boxR11L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(6799241983428195,8159090380113834),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (894,2915,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12RLL : Box := [(4716158501352293,9432317002704587),(367860363105478894,374934600857507334),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (894,2952,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2952,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (894,2952,3,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2952,3,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (894,2952,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 11, 8]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 4, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 11, 8]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 8]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (894,2952,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR14LL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 3, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 3, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 3, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (894,2952,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(367860363105478894,374934600857507334),(0,3537118876014220),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR15LL : Box := [(2358079250676146,4716158501352293),(367860363105478894,374934600857507334),(0,3537118876014220),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(2358079250676146,4716158501352293),(367860363105478894,374934600857507334),(0,3537118876014220),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(2358079250676146,4716158501352293),(374934600857507334,382008838609535774),(0,3537118876014220),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR15RL : Box := [(2358079250676146,4716158501352293),(374934600857507334,382008838609535774),(0,3537118876014220),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR15RLL : Box := [(2358079250676146,4716158501352293),(374934600857507334,382008838609535774),(0,3537118876014220),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 3, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(2358079250676146,4716158501352293),(374934600857507334,382008838609535774),(0,3537118876014220),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(2358079250676146,4716158501352293),(374934600857507334,382008838609535774),(0,3537118876014220),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR15RRL : Box := [(2358079250676146,4716158501352293),(374934600857507334,382008838609535774),(0,3537118876014220),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 3, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(2358079250676146,4716158501352293),(374934600857507334,382008838609535774),(0,3537118876014220),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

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

theorem source_R15 : hybridView.lookup (894,2990,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0894B013
