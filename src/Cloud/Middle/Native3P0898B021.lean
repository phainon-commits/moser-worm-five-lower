import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0898B021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 6, 7, 1, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (898,3475,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(367860363105478894,396157314113592655),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(367860363105478894,396157314113592655),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 7, 1, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(367860363105478894,396157314113592655),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 1, 8, 10]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,0) .done .done) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (898,3475,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(367860363105478894,382008838609535774),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(367860363105478894,382008838609535774),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR02LL : Box := [(56593902016227524,61310060517579817),(367860363105478894,382008838609535774),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR02LLL : Box := [(56593902016227524,61310060517579817),(367860363105478894,374934600857507334),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR02LLL : native3View.lookup (898,3486,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3486,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(56593902016227524,61310060517579817),(374934600857507334,382008838609535774),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR02LLR : native3View.lookup (898,3486,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3486,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,61310060517579817),(367860363105478894,382008838609535774),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,61310060517579817),(367860363105478894,382008838609535774),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR02RL : Box := [(56593902016227524,61310060517579817),(367860363105478894,382008838609535774),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 7, 1, 8, 10, 4, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,61310060517579817),(367860363105478894,382008838609535774),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 10, 4, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (898,3486,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 10, 11]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR03RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR03RLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR03RLL : native3View.lookup (898,3508,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3508,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR03RRL : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR03RRL : native3View.lookup (898,3508,1,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3508,1,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 10]⟩,.terminal⟩] .done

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

theorem source_R03 : hybridView.lookup (898,3508,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 10, 11]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04RLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR04RLL : native3View.lookup (898,3508,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3508,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 10, 11]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 10, 11]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (898,3508,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(367860363105478894,396157314113592655),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(367860363105478894,396157314113592655),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,75458536021636699),(367860363105478894,396157314113592655),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR05RLL : Box := [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR05RLL : native3View.lookup (898,3508,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3508,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8, 10]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (898,3508,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR06RRL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR06RRL : native3View.lookup (898,3511,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3511,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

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

theorem source_R06 : hybridView.lookup (898,3511,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR07L : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10, 11, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (898,3511,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR08L : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR08LL : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨48372552954664960,[10, 11, 0, 2, 12, 1]⟩,.terminal⟩,⟨⟨23685041083262976,[0, 2, 1, 4, 11]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,1) .done .done))

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR08LRL : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR08LRL : native3View.lookup (898,3514,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3514,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (1,3) (.branch (0,0) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done)) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (898,3514,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 9, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR09RL : Box := [(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR09RLL : Box := [(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 8, 10, 11]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR09RLR : native3View.lookup (898,3523,0,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3523,0,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(215764251436867428,219301370312881648),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 10, 11]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (898,3523,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR10LL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR10LLL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 9, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR10LLR : native3View.lookup (898,3711,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3711,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR10LRL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 9, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 9, 8, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨15194117073295616,[11, 0, 2, 1, 4]⟩,.terminal⟩,⟨⟨2098740134077952,[0, 2, 1, 9, 10]⟩,.terminal⟩,⟨⟨27323504969543424,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨27441231861010944,[0, 2, 1, 9, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (898,3711,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR11LLL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 9, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR11LLR : native3View.lookup (898,3711,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3711,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR11LRL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 9, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 10, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (2,1) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)) .done)

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR11RRL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 9, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR11RRR : native3View.lookup (898,3711,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3711,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (898,3711,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12LLL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR12LLL : native3View.lookup (898,3711,3,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3711,3,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 9, 8, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done))) .done) .done)

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 9, 8, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨15194117073295616,[11, 0, 2, 1, 4]⟩,.terminal⟩,⟨⟨2098740134077952,[0, 2, 1, 9, 10]⟩,.terminal⟩,⟨⟨27323504969543424,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨27441231861010944,[0, 2, 1, 9, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (898,3711,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR13LL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR13LLL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR13LLL : native3View.lookup (898,3711,4,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3711,4,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 8, 10, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 10, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR13RL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR13RLL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 8, 10, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR13RRL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR13RRL : native3View.lookup (898,3711,5,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3711,5,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (898,3711,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR14L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR14LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR14LRL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR14LRL : native3View.lookup (898,3713,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3713,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR14LRR : native3View.lookup (898,3713,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,3713,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR14RL : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 9, 4, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 9, 8, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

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

theorem source_R14 : hybridView.lookup (898,3713,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR15LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 9, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR15LRL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,0) .done .done))

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 9, 8, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (0,0) (.branch (2,3) (.branch (1,0) .done .done) .done) .done)) .done)

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (898,3713,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0898B021
