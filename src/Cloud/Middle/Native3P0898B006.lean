import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0898B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 8, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 8, 4, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 8, 5, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (898,1223,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 10, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,0) .done .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def boxR01RLL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (898,1223,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1223,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (898,1223,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 7, 1, 10]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR02LRL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR02LRL : native3View.lookup (898,1231,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1231,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR02LRR : native3View.lookup (898,1231,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1231,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 7, 1, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 7, 1, 8, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (1,1) .done (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)))) .done)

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

theorem source_R02 : hybridView.lookup (898,1231,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 2, 1, 4, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 8, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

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

theorem source_R03 : hybridView.lookup (898,1231,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR04LL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 7, 12, 1, 10, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR04LRL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (898,1231,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1231,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (898,1231,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1231,3,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR04RL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 7, 1, 10, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR04RRL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (898,1231,4,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1231,4,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 8, 10, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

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

theorem source_R04 : hybridView.lookup (898,1231,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR05LL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 7, 12, 1, 10, 11, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR05LRL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR05LRL : native3View.lookup (898,1231,5,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1231,5,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 12, 1, 10, 11, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done))))

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR05RL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 7, 1, 10, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR05RRL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (898,1231,6,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1231,6,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 8, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (898,1231,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR06LL : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 1, 8, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 10]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 1, 8, 10]⟩,.terminal⟩] .done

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

theorem source_R06 : hybridView.lookup (898,1231,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR07L : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR07LL : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 1, 4, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 2, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR07RL : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 1, 4, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 1, 8, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (898,1231,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 12, 1, 10, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR08RL : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 12, 1, 10, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 12, 1, 8, 10, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] .done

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

theorem source_R08 : hybridView.lookup (898,1231,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 12, 1, 10, 11, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR09RL : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (898,1231,7,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR10LL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR10LLL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done (.branch (2,1) .done .done)) .done))) .done)

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 12, 1, 8, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 8, 10]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 8, 10]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (898,1234,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR11L : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR11RL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR11RLL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (898,1234,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1234,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 8, 10]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 8, 10]⟩,.terminal⟩] .done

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

theorem source_R11 : hybridView.lookup (898,1234,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR12L : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR12LL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def boxR12LLL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (898,1234,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1234,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 12, 1, 8, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 2, 12, 1, 8, 4]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (898,1234,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 10]⟩,.terminal⟩] (.branch (1,0) .done (.branch (2,0) .done (.branch (1,1) .done .done)))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (898,1295,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 10]⟩,.terminal⟩] (.branch (1,0) .done (.branch (2,0) .done (.branch (1,1) .done .done)))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (898,1324,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (898,1324,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0898B006
