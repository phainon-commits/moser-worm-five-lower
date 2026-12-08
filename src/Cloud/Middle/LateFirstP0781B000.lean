import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0781B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-23091099564121856,-21757574346970227),(8015504455066187,8610882487532388),(-16318180760227671,-15753532409314883),(10378747102538614,10676470346128883),(-8514914022064855,-5439393586742557),(-831345756238144,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-22603021774361593,-21757574346970227),(8139798040174090,8610882487532388),(-16318180760227671,-16220062096154044),(10424430896582720,10476247512455395),(-5439393586742557,0),(-543756692673370,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 7, 8, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)]
def boxR02L : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)]
def boxR02LL : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)]
def boxR02LLL : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)]
def boxR02LLLL : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,7074237752028440),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)]
def ruleR02LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 7, 4]⟩,.terminal⟩] .done
def boxR02LLLR : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)]
def ruleR02LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done))
def boxR02LLR : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)]
def boxR02LLRL : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,7074237752028440),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)]
def ruleR02LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 7, 4]⟩,.terminal⟩] .done
def boxR02LLRR : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)]
def ruleR02LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR02LR : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(17685594380071100,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(437434271518526,8610882487532388),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR03L : Box := [(56593902016227524,66026219018932111),(438602740625763297,445676978377791737),(0,14148475504056880),(-16318180760227671,-10878787173485114),(437434271518526,8610882487532388),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨29498216643637248,[2, 1, 3, 8, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,66026219018932111),(445676978377791737,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(437434271518526,8610882487532388),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR03RL : Box := [(56593902016227524,66026219018932111),(445676978377791737,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(437434271518526,8610882487532388),(-21757574346970227,-16318180760227671),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR03RLL : Box := [(56593902016227524,61310060517579817),(445676978377791737,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(437434271518526,8610882487532388),(-21757574346970227,-16318180760227671),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4]⟩,.terminal⟩] .done
def boxR03RLR : Box := [(61310060517579817,66026219018932111),(445676978377791737,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(437434271518526,8610882487532388),(-21757574346970227,-16318180760227671),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨29498216643637248,[2, 1, 3, 8, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR03RR : Box := [(56593902016227524,66026219018932111),(445676978377791737,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(437434271518526,8610882487532388),(-21757574346970227,-16318180760227671),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨29498216643637248,[2, 1, 3, 8, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04 : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(1824060170868584,8610882487532388),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR04L : Box := [(56593902016227524,66026219018932111),(438602740625763297,445676978377791737),(0,14148475504056880),(-21757574346970227,-16318180760227671),(1824060170868584,8610882487532388),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨29498216643637248,[2, 1, 3, 8, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04R : Box := [(56593902016227524,66026219018932111),(445676978377791737,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(1824060170868584,8610882487532388),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR04RL : Box := [(56593902016227524,66026219018932111),(445676978377791737,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(1824060170868584,8610882487532388),(-21757574346970227,-16318180760227671),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR04RLL : Box := [(56593902016227524,61310060517579817),(445676978377791737,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(1824060170868584,8610882487532388),(-21757574346970227,-16318180760227671),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4]⟩,.terminal⟩] .done
def boxR04RLR : Box := [(61310060517579817,66026219018932111),(445676978377791737,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(1824060170868584,8610882487532388),(-21757574346970227,-16318180760227671),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨29498216643637248,[2, 1, 3, 8, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04RR : Box := [(56593902016227524,66026219018932111),(445676978377791737,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(1824060170868584,8610882487532388),(-21757574346970227,-16318180760227671),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨29498216643637248,[2, 1, 3, 8, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR05 : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def boxR05L : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]
def boxR05LL : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]
def boxR05LLL : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 3, 8, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR05LLR : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨29498216643637248,[2, 1, 3, 8, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR05LR : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨29498216643637248,[2, 1, 3, 8, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR05R : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨29498216643637248,[2, 1, 3, 8, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR06 : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(8610882487532388,17080135773983230),(-21757574346970227,-10878787173485114),(507998111632047,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨29498216643637248,[2, 1, 3, 8, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2, 1, 4, 0]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02LLLL,boxR02LLLL),(ruleR02LLLR,boxR02LLLR),(ruleR02LLRL,boxR02LLRL),(ruleR02LLRR,boxR02LLRR),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03RLL,boxR03RLL),(ruleR03RLR,boxR03RLR),(ruleR03RR,boxR03RR),(ruleR04L,boxR04L),(ruleR04RLL,boxR04RLL),(ruleR04RLR,boxR04RLR),(ruleR04RR,boxR04RR),(ruleR05LLL,boxR05LLL),(ruleR05LLR,boxR05LLR),(ruleR05LR,boxR05LR),(ruleR05R,boxR05R),(ruleR06,boxR06)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((781,37,8,0),boxR00),((781,37,10,0),boxR01),((781,139,7,0),boxR02),((781,822,0,0),boxR03),((781,822,1,0),boxR04),((781,822,2,0),boxR05),((781,822,7,0),boxR06)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 781 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 781 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (781,37,8,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (781,37,10,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02LLLL : EfficientHigh.check ruleR02LLLL boxR02LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLL boxR02LLLL).symm.trans geometryR02LLLL) hit
theorem geometryR02LLLR : EfficientHigh.check ruleR02LLLR boxR02LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLR boxR02LLLR).symm.trans geometryR02LLLR) hit
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 2 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right
theorem geometryR02LLRL : EfficientHigh.check ruleR02LLRL boxR02LLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRL boxR02LLRL).symm.trans geometryR02LLRL) hit
theorem geometryR02LLRR : EfficientHigh.check ruleR02LLRR boxR02LLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRR boxR02LLRR).symm.trans geometryR02LLRR) hit
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLR 2 hit with left | right
  · exact areaR02LLRL p w left
  · exact areaR02LLRR p w right
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 4 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (781,139,7,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit
theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 0 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (781,822,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit
theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 0 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (781,822,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit
theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (781,822,2,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (781,822,7,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
end FifthStrict.CloudMiddle.LateFirstP0781B000
