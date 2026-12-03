import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B172
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) (.branch (1,0) .done .done) .done)))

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
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,6984,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,6984,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 4, 5]⟩,(.cut 1 7 true (.side 7 true) (.cut 2 6 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,6984,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 7 true (.side 7 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (625,6984,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6984,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done .done)))

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,6984,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,6985,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done))

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,6985,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 3, 4, 5]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,0) (.branch (0,1) (.branch (2,1) .done .done) .done) .done))

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,6985,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,6985,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RRL : native3View.lookup (625,6985,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6985,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,6985,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 4, 5]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done))

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,6985,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) (.branch (0,1) .done .done) .done) .done))

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (625,6985,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6985,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,6985,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (625,6986,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6986,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨36107842990102784,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨16767203832765952,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨13108063518748672,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨6074483696310528,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨36107842990102784,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨16767203832765952,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨13108063518748672,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨6074483696310528,[0, 2, 7, 1, 5]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,6986,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LL : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12LRL : native3View.lookup (625,6986,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6986,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨36107842990102784,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨16767203832765952,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨13108063518748672,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨6074483696310528,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨36107842990102784,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨16767203832765952,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨13108063518748672,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨6074483696310528,[0, 2, 7, 1, 5]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,6986,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 3, 4, 5]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨36107842990102784,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨16767203832765952,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨13108063518748672,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨6074483696310528,[0, 2, 7, 1, 5]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,6986,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14LL : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14LRL : native3View.lookup (625,6986,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6986,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨36107842990102784,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨16767203832765952,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨13108063518748672,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨6074483696310528,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨36107842990102784,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨16767203832765952,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨13108063518748672,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨6074483696310528,[0, 2, 7, 1, 5]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,6986,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨47770682337086208,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨885599516050432,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨23401312184791296,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,6987,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B172
