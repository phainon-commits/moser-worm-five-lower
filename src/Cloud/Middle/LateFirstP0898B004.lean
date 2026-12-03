import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0898B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-20066090781644205,-16318180760227671),(-7711622448913498,-5665041221896387),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 12, 1, 8, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done))

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (898,2459,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-7952182403153478,-4947707873248814),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(-7952182403153478,-4947707873248814),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(-7952182403153478,-4947707873248814),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 12, 1, 8, 10, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (898,2459,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(56593902016227524,57772941641565597),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RLLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RLLLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR02RLLLL : EfficientHigh.check ruleR02RLLLL boxR02RLLLL = true := by decide +kernel

theorem areaR02RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLL boxR02RLLLL).symm.trans geometryR02RLLLL) hit

def boxR02RLLLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 8, 10, 4]⟩,.terminal⟩] .done

theorem geometryR02RLLLR : EfficientHigh.check ruleR02RLLLR boxR02RLLLR = true := by decide +kernel

theorem areaR02RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLR boxR02RLLLR).symm.trans geometryR02RLLLR) hit

theorem areaR02RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLL 5 hit with left | right
  · exact areaR02RLLLL p w left
  · exact areaR02RLLLR p w right

def boxR02RLLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 12, 1, 8, 10, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR02RLLR : EfficientHigh.check ruleR02RLLR boxR02RLLR = true := by decide +kernel

theorem areaR02RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLR boxR02RLLR).symm.trans geometryR02RLLR) hit

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLL 3 hit with left | right
  · exact areaR02RLLL p w left
  · exact areaR02RLLR p w right

def boxR02RLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RLRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RLRLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 12, 1, 10, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLL : EfficientHigh.check ruleR02RLRLL boxR02RLRLL = true := by decide +kernel

theorem areaR02RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLL boxR02RLRLL).symm.trans geometryR02RLRLL) hit

def boxR02RLRLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 8, 10, 4]⟩,.terminal⟩] .done

theorem geometryR02RLRLR : EfficientHigh.check ruleR02RLRLR boxR02RLRLR = true := by decide +kernel

theorem areaR02RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLR boxR02RLRLR).symm.trans geometryR02RLRLR) hit

theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRL 5 hit with left | right
  · exact areaR02RLRLL p w left
  · exact areaR02RLRLR p w right

def boxR02RLRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RLRRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 12, 1, 10, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRL : EfficientHigh.check ruleR02RLRRL boxR02RLRRL = true := by decide +kernel

theorem areaR02RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRL boxR02RLRRL).symm.trans geometryR02RLRRL) hit

def boxR02RLRRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRR : EfficientHigh.check ruleR02RLRRR boxR02RLRRR = true := by decide +kernel

theorem areaR02RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRR boxR02RLRRR).symm.trans geometryR02RLRRR) hit

theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRR 5 hit with left | right
  · exact areaR02RLRRL p w left
  · exact areaR02RLRRR p w right

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 3 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RRLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RRLLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 12, 1, 8, 10, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRLLL : EfficientHigh.check ruleR02RRLLL boxR02RRLLL = true := by decide +kernel

theorem areaR02RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLLL boxR02RRLLL).symm.trans geometryR02RRLLL) hit

def boxR02RRLLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 8, 10, 4]⟩,.terminal⟩] .done

theorem geometryR02RRLLR : EfficientHigh.check ruleR02RRLLR boxR02RRLLR = true := by decide +kernel

theorem areaR02RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLLR boxR02RRLLR).symm.trans geometryR02RRLLR) hit

theorem areaR02RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRLL 5 hit with left | right
  · exact areaR02RRLLL p w left
  · exact areaR02RRLLR p w right

def boxR02RRLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 12, 1, 8, 10, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRLR : EfficientHigh.check ruleR02RRLR boxR02RRLR = true := by decide +kernel

theorem areaR02RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLR boxR02RRLR).symm.trans geometryR02RRLR) hit

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRL 3 hit with left | right
  · exact areaR02RRLL p w left
  · exact areaR02RRLR p w right

def boxR02RRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RRRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RRRLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RRRLLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 12, 1, 10, 4]⟩,.terminal⟩] .done

theorem geometryR02RRRLLL : EfficientHigh.check ruleR02RRRLLL boxR02RRRLLL = true := by decide +kernel

theorem areaR02RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLL boxR02RRRLLL).symm.trans geometryR02RRRLLL) hit

def boxR02RRRLLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 12, 1, 8, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLLR : EfficientHigh.check ruleR02RRRLLR boxR02RRRLLR = true := by decide +kernel

theorem areaR02RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLR boxR02RRRLLR).symm.trans geometryR02RRRLLR) hit

theorem areaR02RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLL 6 hit with left | right
  · exact areaR02RRRLLL p w left
  · exact areaR02RRRLLR p w right

def boxR02RRRLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 8, 10, 4]⟩,.terminal⟩] .done

theorem geometryR02RRRLR : EfficientHigh.check ruleR02RRRLR boxR02RRRLR = true := by decide +kernel

theorem areaR02RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLR boxR02RRRLR).symm.trans geometryR02RRRLR) hit

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRL 5 hit with left | right
  · exact areaR02RRRLL p w left
  · exact areaR02RRRLR p w right

def boxR02RRRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RRRRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 12, 1, 10, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRL : EfficientHigh.check ruleR02RRRRL boxR02RRRRL = true := by decide +kernel

theorem areaR02RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRL boxR02RRRRL).symm.trans geometryR02RRRRL) hit

def boxR02RRRRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 8, 10, 4]⟩,.terminal⟩] .done

theorem geometryR02RRRRR : EfficientHigh.check ruleR02RRRRR boxR02RRRRR = true := by decide +kernel

theorem areaR02RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRR boxR02RRRRR).symm.trans geometryR02RRRRR) hit

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRR 5 hit with left | right
  · exact areaR02RRRRL p w left
  · exact areaR02RRRRR p w right

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 3 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (898,2459,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-5500074727833776),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 8, 10]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (898,2703,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-7638424183161950,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (898,2864,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(56593902016227524,57772941641565597),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RLL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit

def boxR05RLR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-3767261088295421,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RLRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-3767261088295421,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05RLRL : EfficientHigh.check ruleR05RLRL boxR05RLRL = true := by decide +kernel

theorem areaR05RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRL boxR05RLRL).symm.trans geometryR05RLRL) hit

def boxR05RLRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-3767261088295421,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRR : EfficientHigh.check ruleR05RLRR boxR05RLRR = true := by decide +kernel

theorem areaR05RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRR boxR05RLRR).symm.trans geometryR05RLRR) hit

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLR 7 hit with left | right
  · exact areaR05RLRL p w left
  · exact areaR05RLRR p w right

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 4 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-3229080932824647,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RRLL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-3229080932824647,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05RRLL : EfficientHigh.check ruleR05RRLL boxR05RRLL = true := by decide +kernel

theorem areaR05RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLL boxR05RRLL).symm.trans geometryR05RRLL) hit

def boxR05RRLR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-3229080932824647,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLR : EfficientHigh.check ruleR05RRLR boxR05RRLR = true := by decide +kernel

theorem areaR05RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLR boxR05RRLR).symm.trans geometryR05RRLR) hit

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRL 7 hit with left | right
  · exact areaR05RRLL p w left
  · exact areaR05RRLR p w right

def boxR05RRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RRRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRR : EfficientHigh.check ruleR05RRRR boxR05RRRR = true := by decide +kernel

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRR boxR05RRRR).symm.trans geometryR05RRRR) hit

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 7 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (898,2864,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-3767261088295421,-3229080932824647),(-10878787173485114,-8159090380113836),(-7075089442188475,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,0) .done (.branch (2,3) .done .done)) .done))

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (898,2867,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-719928863184818),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (898,2867,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-2625989134916684),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 10]⟩,(.rotate 3 .terminal)⟩] (.branch (0,1) .done (.branch (2,1) (.branch (1,3) (.branch (1,0) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done)) .done) .done))

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (898,2920,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(-6799241983428197,-5439393586742557),(-3995600795162508,-2152720621883098),(-10745513771008205,-5439393586742557),(-4305441243766195,-2984750925264601),(-2719696793371279,0),(2152720621883097,4040337752420956)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 11]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (898,2934,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,62489100142917890),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-1147313982638815),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (898,2961,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-795255710264247),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-795255710264247),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-795255710264247),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done .done) .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit

def boxR11LR : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-795255710264247),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-795255710264247),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (898,2961,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-1329915852266268),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 4, 10, 11]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (898,2961,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨37157649970276608,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨34899944067651328,[2, 1, 8, 4, 10, 0]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (898,3029,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-1231510398968372),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 10]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (898,3170,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1974068228984862),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 4, 10]⟩,.terminal⟩] (.branch (1,1) (.branch (1,3) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) .done .done))) .done) .done)

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (898,3170,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0898B004
