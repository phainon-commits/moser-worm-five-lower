import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B050
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-4663640984880615,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-5088298003824335),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨12601456994713344,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨3519751811028224,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨38334443459868416,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨3239725749930496,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨14362216022387456,[4, 6, 2, 1, 3]⟩,.terminal⟩] .done
def boxR01 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-4663640984880615,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-5088298003824335),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨12601456994713344,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨3519751811028224,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨38334443459868416,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨3239725749930496,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨14362216022387456,[4, 6, 2, 1, 3]⟩,.terminal⟩] .done
def boxR02 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-5611501708950267,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-4853455099095324),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 4, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-5611458474393844,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-4853518509778077),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-5611499547222446,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-4853457260823145),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-5611458474393844,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-4853518509778077),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR06 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8485384820028112,-7534522176590841),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-97635157617630)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨53513220079797760,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨18348815143614464,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨195558814515712,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩] .done
def boxR08 : Box := [(73100456770960552,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-6727251943384680,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩] .done
def boxR09 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-7189585356235041,-6458161865649292),(-16318180760227671,-14958332363542032),(-8610882487532389,-7685260178134721),(-4079545190056918,-2719696793371279),(-1076360310941549,-129067400712915)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done
def boxR10 : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,1768559438007110),(-12238635570170754,-11558711371827934),(-7467626788589790,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨24854117311493632,[0, 6, 2, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨47203476726434304,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done
def boxR11 : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨19040089798742272,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨41469358473127168,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨5056880779803392,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨6491264986255104,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR12 : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,-79431247635829)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨18561856839056896,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨41824786057540096,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨5236700358048256,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨6434250783282688,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR13 : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(1768559438007110,3537118876014220),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨52698152814012416,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨17867568741266944,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨1491872482648576,[6, 2, 7, 10, 1, 11, 12, 0]⟩,.terminal⟩] .done
def boxR14 : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,-86007223667730)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨18394866005095936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨53662728032832000,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done
def boxR15 : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,-107888953249227)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done (.branch (1,0) .done .done)) .done))
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,30943,8,0),boxR00),((768,30943,9,0),boxR01),((768,30943,10,0),boxR02),((768,30943,11,0),boxR03),((768,30943,12,0),boxR04),((768,30943,13,0),boxR05),((768,31001,21,0),boxR06),((768,31003,4,0),boxR07),((768,31022,17,0),boxR08),((768,31035,4,0),boxR09),((768,31054,6,0),boxR10),((768,31054,19,0),boxR11),((768,31054,23,0),boxR12),((768,31055,8,0),boxR13),((768,31055,16,0),boxR14),((768,31055,17,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,30943,8,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,30943,9,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,30943,10,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (768,30943,11,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,30943,12,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (768,30943,13,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,31001,21,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,31003,4,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,31022,17,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,31035,4,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,31054,6,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,31054,19,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (768,31054,23,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,31055,8,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,31055,16,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,31055,17,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B050
