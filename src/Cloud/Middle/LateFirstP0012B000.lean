import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0012B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,17685594380071100),(0,7074237752028440),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,538180155470774),(-19037877553598949,-16318180760227671),(2449952432682026,4305441243766194),(-8159090380113836,-5439393586742557),(-6329175169441699,-4305441243766195)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 11, 7, 4, 8, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(16506554754733027,17685594380071100),(0,7074237752028440),(21222713256085320,24759832132099540),(-21757574346970227,-19881955526415623),(0,538180155470774),(-21556623731596955,-19037877553598949),(2815040159210532,4305441243766194),(-8159090380113836,-5439393586742557),(-5491841427139003,-4305441243766195)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 11, 4, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)
def boxR02 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(21222713256085320,22991272694092430),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(430774708677540,7274080091003915),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def boxR02L : Box := [(4716158501352293,7074237752028440),(0,14148475504056880),(21222713256085320,22991272694092430),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(430774708677540,7274080091003915),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(21222713256085320,22991272694092430),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(430774708677540,7274080091003915),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def boxR02RL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(21222713256085320,22991272694092430),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-10878787173485114),(430774708677540,7274080091003915),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def boxR02RLL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(21222713256085320,22991272694092430),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-10878787173485114),(430774708677540,7274080091003915),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744)]
def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 4, 0]⟩,.terminal⟩] .done
def boxR02RLR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(21222713256085320,22991272694092430),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-10878787173485114),(430774708677540,7274080091003915),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]
def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4]⟩,.terminal⟩] .done
def boxR02RR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(21222713256085320,22991272694092430),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(430774708677540,7274080091003915),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(5961873113048406,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 4, 8, 0, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02L,boxR02L),(ruleR02RLL,boxR02RLL),(ruleR02RLR,boxR02RLR),(ruleR02RR,boxR02RR),(ruleR03,boxR03)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((12,367,0,0),boxR00),((12,367,1,0),boxR01),((12,380,0,0),boxR02),((12,739,11,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 12 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 12 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (12,367,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (12,367,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit
theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (12,380,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (12,739,11,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
end FifthStrict.CloudMiddle.LateFirstP0012B000
