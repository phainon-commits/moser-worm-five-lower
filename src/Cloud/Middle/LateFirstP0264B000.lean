import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0264B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-2174100110034151,-375550489182813),(-8106647223461002,-5439393586742557),(-3799605580531225,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(0,7074237752028440),(-24477271140341506,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-2045697800914206,-179062400608310),(-8556144656797417,-5439393586742557),(-1620864961441032,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)]
def boxR02L : Box := [(56593902016227524,57772941641565597),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)]
def boxR02RL : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)]
def boxR02RLL : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,4843621399236968),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)]
def boxR02RLLL : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-24477271140341506,-21757574346970227),(4305441243766194,4843621399236968),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR02RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done
def boxR02RLLR : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,4843621399236968),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR02RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 8, 5, 1, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02RLR : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4843621399236968,5381801554707742),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)]
def boxR02RLRL : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-24477271140341506,-21757574346970227),(4843621399236968,5381801554707742),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR02RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done
def boxR02RLRR : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-24477271140341506,-21757574346970227),(4843621399236968,5381801554707742),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR02RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR02RR : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,1) (.branch (1,0) (.branch (0,1) .done .done) .done) .done)) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02L,boxR02L),(ruleR02RLLL,boxR02RLLL),(ruleR02RLLR,boxR02RLLR),(ruleR02RLRL,boxR02RLRL),(ruleR02RLRR,boxR02RLRR),(ruleR02RR,boxR02RR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((264,109,1,0),boxR00),((264,109,2,0),boxR01),((264,109,13,0),boxR02)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 264 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 264 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (264,109,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (264,109,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RLLL : EfficientHigh.check ruleR02RLLL boxR02RLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLL boxR02RLLL).symm.trans geometryR02RLLL) hit
theorem geometryR02RLLR : EfficientHigh.check ruleR02RLLR boxR02RLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLR boxR02RLLR).symm.trans geometryR02RLLR) hit
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLL 2 hit with left | right
  · exact areaR02RLLL p w left
  · exact areaR02RLLR p w right
theorem geometryR02RLRL : EfficientHigh.check ruleR02RLRL boxR02RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRL boxR02RLRL).symm.trans geometryR02RLRL) hit
theorem geometryR02RLRR : EfficientHigh.check ruleR02RLRR boxR02RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRR boxR02RLRR).symm.trans geometryR02RLRR) hit
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 2 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit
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
theorem source_R02 : stationaryView.lookup (264,109,13,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
end FifthStrict.CloudMiddle.LateFirstP0264B000
