import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0898B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(367860363105478894,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(212227132560853208,219301370312881648),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (898,2406,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (898,2447,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2447,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (898,2447,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2447,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (1,3) (.branch (1,1) (.branch (2,0) .done .done) .done) .done)) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (898,2447,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (1,3) .done (.branch (2,1) .done .done)) .done)))

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR02LRL : native3View.lookup (898,2447,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2447,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))) .done)

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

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

def boxR02R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR02RRL : native3View.lookup (898,2447,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2447,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (898,2447,4,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2447,4,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (898,2447,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 4, 5, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,3) .done (.branch (1,1) .done .done)))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (898,2447,5,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2447,5,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (898,2447,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done))))

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (898,2447,6,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2447,6,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR04RLL : native3View.lookup (898,2447,7,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2447,7,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 7, 12, 1, 8, 10, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (0,0) .done (.branch (1,0) (.branch (2,3) .done (.branch (2,0) .done .done)) .done))

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (898,2447,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 4, 10, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 4, 10, 11]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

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

theorem source_R05 : hybridView.lookup (898,2447,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR06LLL : native3View.lookup (898,2453,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2453,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 1, 8, 10]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 8, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 12, 1, 8, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 8, 10]⟩,(.rotate 5 .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (898,2453,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 2, 1, 8, 4, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (1,1) (.branch (0,0) (.branch (2,0) .done .done) .done) .done))

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 2, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 12, 1, 8, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (898,2453,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR08LLL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR08LLL : native3View.lookup (898,2453,1,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2453,1,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 8, 10, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (898,2453,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR09LLL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR09LLL : native3View.lookup (898,2459,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2459,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (898,2459,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR10LLL : native3View.lookup (898,2459,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2459,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 12, 1, 8, 10, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (898,2459,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 12, 1, 3, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 12, 1, 3, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 12, 1, 8, 10, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (898,2490,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 3, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR12RLL : native3View.lookup (898,2490,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2490,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨33105548149709568,[4, 11, 0, 2, 12, 1]⟩,(.rotate 1 .terminal)⟩,⟨⟨2484658101826048,[11, 0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨6087126897397504,[10, 11, 0, 2, 12, 1]⟩,.terminal⟩,⟨⟨30380260888994816,[2, 1, 3, 10, 11, 0]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (898,2490,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR13LLL : Box := [(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(215764251436867428,219301370312881648),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR13LLL : native3View.lookup (898,2490,1,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,2490,1,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(215764251436867428,219301370312881648),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨33105548149709568,[4, 11, 0, 2, 12, 1]⟩,(.rotate 1 .terminal)⟩,⟨⟨2484658101826048,[11, 0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨6087126897397504,[10, 11, 0, 2, 12, 1]⟩,.terminal⟩,⟨⟨30380260888994816,[2, 1, 3, 10, 11, 0]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 12, 1, 3, 8, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (898,2490,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 10, 11, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (898,2494,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 3, 10, 4, 11]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 3, 8, 10, 4, 11]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (898,2494,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0898B013
