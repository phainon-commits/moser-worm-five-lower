import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B189
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (880,22270,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22270,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨44990860611480832,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨27066733426447104,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (880,22270,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22270,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨44990860611480832,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨27066733426447104,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00RLL : native3View.lookup (880,22270,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22270,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨44990860611480832,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨27066733426447104,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00RRL : native3View.lookup (880,22270,3,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22270,3,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨44990860611480832,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨27066733426447104,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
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

theorem source_R00 : hybridView.lookup (880,22270,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,22270,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (880,22270,4,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22270,4,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨44990860611480832,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨27066733426447104,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(14148475504056880,21222713256085320),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,0) (.branch (2,3) .done .done) .done) .done))

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨44990860611480832,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨27066733426447104,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,66026219018932111),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,22270,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (880,22311,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (880,22311,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22311,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,22311,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR05RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,22358,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-4305441243766195,0),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,22366,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-4305441243766195,0),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,22366,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR08LRL : native3View.lookup (880,22373,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22373,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (0,1) (.branch (0,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done)) .done) .done))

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

def boxR08R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,22373,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09LRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (0,1) (.branch (0,3) .done (.branch (2,1) (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done)) .done) .done))

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (880,22373,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22373,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,22373,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR10LLL : native3View.lookup (880,22373,2,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22373,2,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR10LLR : native3View.lookup (880,22373,3,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22373,3,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done (.branch (1,0) (.branch (2,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done)) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,22373,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11LLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR11LLL : native3View.lookup (880,22373,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22373,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR11LLR : native3View.lookup (880,22373,5,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22373,5,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-4305441243766195,0),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R11 : hybridView.lookup (880,22373,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR12LRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (0,1) .done .done) .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,22379,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR13LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR13LRL : native3View.lookup (880,22382,3,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22382,3,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-4305441243766195,0),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,22382,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-4305441243766195,0),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,22382,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨37824575006912512,[10, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10239282888215296,[0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨23993736142800128,[0, 2, 10, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (880,22434,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22434,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨37824575006912512,[10, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10239282888215296,[0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨23993736142800128,[0, 2, 10, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done (.branch (1,0) (.branch (2,3) (.branch (0,0) .done .done) .done) .done)))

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
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,22434,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B189
