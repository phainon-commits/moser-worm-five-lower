import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0131B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(-2749801375296415,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 9, 4, 8, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (131,248,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-3229080932824647,-2690900777353873),(-21757574346970227,-16318180760227671),(-3047389871185832,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 9, 4, 8, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (131,248,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-3419599770309047,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(16506554754733027,17685594380071100),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-3419599770309047,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LL : Box := [(16506554754733027,17685594380071100),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-10878787173485114),(-3419599770309047,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LLL : Box := [(16506554754733027,17685594380071100),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-3767261088295421),(-16318180760227671,-10878787173485114),(-3419599770309047,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LLLL : Box := [(16506554754733027,17685594380071100),(14148475504056880,21222713256085320),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-3767261088295421),(-16318180760227671,-10878787173485114),(-3419599770309047,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LLLLL : Box := [(16506554754733027,17685594380071100),(14148475504056880,21222713256085320),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-3767261088295421),(-16318180760227671,-10878787173485114),(-3419599770309047,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 7, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02LLLLL : EfficientHigh.check ruleR02LLLLL boxR02LLLLL = true := by decide +kernel

theorem areaR02LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLL boxR02LLLLL).symm.trans geometryR02LLLLL) hit

def boxR02LLLLR : Box := [(16506554754733027,17685594380071100),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-3767261088295421),(-16318180760227671,-10878787173485114),(-3419599770309047,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 12, 1, 7, 4, 10, 11]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR02LLLLR : EfficientHigh.check ruleR02LLLLR boxR02LLLLR = true := by decide +kernel

theorem areaR02LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLR boxR02LLLLR).symm.trans geometryR02LLLLR) hit

theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLL 2 hit with left | right
  · exact areaR02LLLLL p w left
  · exact areaR02LLLLR p w right

def boxR02LLLR : Box := [(16506554754733027,17685594380071100),(21222713256085320,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-3767261088295421),(-16318180760227671,-10878787173485114),(-3419599770309047,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 12, 1, 7, 4, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR02LLLR : EfficientHigh.check ruleR02LLLR boxR02LLLR = true := by decide +kernel

theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLR boxR02LLLR).symm.trans geometryR02LLLR) hit

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 1 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right

def boxR02LLR : Box := [(16506554754733027,17685594380071100),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-3767261088295421,-3229080932824647),(-16318180760227671,-10878787173485114),(-3419599770309047,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 7, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done))

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 4 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(16506554754733027,17685594380071100),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-3419599770309047,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 7, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(17685594380071100,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-3419599770309047,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (131,248,11,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-3402002585269044,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 1, 9, 7, 4, 10, 11]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,0) (.branch (2,3) (.branch (1,1) .done (.branch (0,0) .done (.branch (2,0) .done (.branch (0,1) .done .done)))) .done) .done) .done)

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (131,248,12,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6996342021120067,-6458161865649292),(-19037877553598949,-16323534639464687),(-9954546928741094,-8610882487532389),(-8137337273337696,-5439393586742557),(0,1549406886585500)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 6, 1, 7, 10, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (131,780,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6996342021120067,-6458161865649292),(-19037877553598949,-17562330781766235),(-9420738507500601,-8661785413112661),(-6878475252824406,-5439393586742557),(0,930319023377059)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 1, 7, 10, 4]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (131,780,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-10600365997609785,-8610882487532389),(-8159090380113836,-5439393586742557),(0,1707430631462557)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 10, 4]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (131,780,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-6151891870830184),(-8159090380113836,-5439393586742557),(0,1706849126678671)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (131,784,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-7534522176590841,-6996342021120067),(-21757574346970227,-19037877553598949),(-8610882487532389,-6729301621647087),(-8159090380113836,-5439393586742557),(0,1124343462811405)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 10, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (131,784,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5328535860618966),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (131,823,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-5381801554707744),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10L : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-5919981710178518),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LL : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-6189071787913905),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6189071787913905,-5919981710178518),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LRL : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6189071787913905,-5919981710178518),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10LRLL : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6189071787913905,-5919981710178518),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 5, 2, 12, 1, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLL : EfficientHigh.check ruleR10LRLL boxR10LRLL = true := by decide +kernel

theorem areaR10LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLL boxR10LRLL).symm.trans geometryR10LRLL) hit

def boxR10LRLR : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6189071787913905,-5919981710178518),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR10LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 6, 12, 1, 7, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10LRLR : EfficientHigh.check ruleR10LRLR boxR10LRLR = true := by decide +kernel

theorem areaR10LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLR boxR10LRLR).symm.trans geometryR10LRLR) hit

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRL 8 hit with left | right
  · exact areaR10LRLL p w left
  · exact areaR10LRLR p w right

def boxR10LRR : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6189071787913905,-5919981710178518),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR10LRRL : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6189071787913905,-5919981710178518),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR10LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 12, 1, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10LRRL : EfficientHigh.check ruleR10LRRL boxR10LRRL = true := by decide +kernel

theorem areaR10LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRL boxR10LRRL).symm.trans geometryR10LRRL) hit

def boxR10LRRR : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6189071787913905,-5919981710178518),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR10LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 12, 1, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (0,1) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done))) .done))

theorem geometryR10LRRR : EfficientHigh.check ruleR10LRRR boxR10LRRR = true := by decide +kernel

theorem areaR10LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRR boxR10LRRR).symm.trans geometryR10LRRR) hit

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRR 8 hit with left | right
  · exact areaR10LRRL p w left
  · exact areaR10LRRR p w right

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5919981710178518,-5381801554707744),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RL : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5919981710178518,-5650891632443131),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RLL : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5919981710178518,-5650891632443131),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10RLLL : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5919981710178518,-5650891632443131),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 5, 2, 12, 1, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR10RLLL : EfficientHigh.check ruleR10RLLL boxR10RLLL = true := by decide +kernel

theorem areaR10RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLL boxR10RLLL).symm.trans geometryR10RLLL) hit

def boxR10RLLR : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5919981710178518,-5650891632443131),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR10RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 6, 12, 1, 7, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10RLLR : EfficientHigh.check ruleR10RLLR boxR10RLLR = true := by decide +kernel

theorem areaR10RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLR boxR10RLLR).symm.trans geometryR10RLLR) hit

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLL 8 hit with left | right
  · exact areaR10RLLL p w left
  · exact areaR10RLLR p w right

def boxR10RLR : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5919981710178518,-5650891632443131),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR10RLRL : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5919981710178518,-5650891632443131),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR10RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 12, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRL : EfficientHigh.check ruleR10RLRL boxR10RLRL = true := by decide +kernel

theorem areaR10RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRL boxR10RLRL).symm.trans geometryR10RLRL) hit

def boxR10RLRR : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5919981710178518,-5650891632443131),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR10RLRRL : Box := [(58362461454234633,58657221360569151),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5919981710178518,-5650891632443131),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR10RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLRRL : EfficientHigh.check ruleR10RLRRL boxR10RLRRL = true := by decide +kernel

theorem areaR10RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRL boxR10RLRRL).symm.trans geometryR10RLRRL) hit

def boxR10RLRRR : Box := [(58657221360569151,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5919981710178518,-5650891632443131),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR10RLRRRL : Box := [(58657221360569151,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5919981710178518,-5785436671310825),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR10RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 12, 1, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLRRRL : EfficientHigh.check ruleR10RLRRRL boxR10RLRRRL = true := by decide +kernel

theorem areaR10RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRRL boxR10RLRRRL).symm.trans geometryR10RLRRRL) hit

def boxR10RLRRRR : Box := [(58657221360569151,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5785436671310825,-5650891632443131),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR10RLRRRRL : Box := [(58657221360569151,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,224607048626902978),(-23117422743655867,-21757574346970227),(-5785436671310825,-5650891632443131),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR10RLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 12, 1, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRRRRL : EfficientHigh.check ruleR10RLRRRRL boxR10RLRRRRL = true := by decide +kernel

theorem areaR10RLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRRRL boxR10RLRRRRL).symm.trans geometryR10RLRRRRL) hit

def boxR10RLRRRRR : Box := [(58657221360569151,58951981266903670),(21222713256085320,24759832132099540),(224607048626902978,226375608064910089),(-23117422743655867,-21757574346970227),(-5785436671310825,-5650891632443131),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR10RLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 6, 12, 1, 9, 7, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RLRRRRR : EfficientHigh.check ruleR10RLRRRRR boxR10RLRRRRR = true := by decide +kernel

theorem areaR10RLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRRRR boxR10RLRRRRR).symm.trans geometryR10RLRRRRR) hit

theorem areaR10RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRRRR 2 hit with left | right
  · exact areaR10RLRRRRL p w left
  · exact areaR10RLRRRRR p w right

theorem areaR10RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRRR 4 hit with left | right
  · exact areaR10RLRRRL p w left
  · exact areaR10RLRRRR p w right

theorem areaR10RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRR 0 hit with left | right
  · exact areaR10RLRRL p w left
  · exact areaR10RLRRR p w right

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLR 8 hit with left | right
  · exact areaR10RLRL p w left
  · exact areaR10RLRR p w right

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5650891632443131,-5381801554707744),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 6, 12, 1, 7, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (131,996,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(28296951008113761,29181230727117316),(224607048626902978,226375608064910089),(-22097536446141637,-21757574346970227),(-7144968014582696,-6458161865649292),(-20397725950284588,-19037877553598949),(-10183313937140827,-9687242798473938),(-5439393586742557,-4079545190056918),(0,569013599959604)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 5, 2, 12, 1, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (131,1008,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-5879736102756454,-1031870511230651),(-8159090380113836,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7, 8, 10]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done))

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (131,1255,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-1187182728844061,0),(-28666062308287370,-21757574346970227),(-4021259783823474,-1423161981831049),(-8159090380113836,-5439393586742557),(4305441243766194,6034257127987327)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 7, 10, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (131,1463,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1633550700871409,-1076360310941549),(-21757574346970227,-16993335916781081),(-4305441243766195,-3071178965281513),(-8159090380113836,-5439393586742557),(4305441243766194,5708674256814175)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 9, 7, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (131,1720,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-6502217158068141,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,6315965571302666)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-6502217158068141,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,5310703407534430)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-6502217158068141,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,4808072325650312)]

def boxR15LLL : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(-6502217158068141,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,4808072325650312)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨24584159319483648,[0, 2, 1, 9, 10]⟩,.terminal⟩,⟨⟨28874905199343360,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨18598529519100928,[4, 0, 2, 1, 9]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit

def boxR15LLR : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(-6502217158068141,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,4808072325650312)]

def boxR15LLRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(-6502217158068141,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,4808072325650312)]

def ruleR15LLRL : FullHigh.Rule := .corner [⟨⟨24584159319483648,[0, 2, 1, 9, 10]⟩,.terminal⟩,⟨⟨28874905199343360,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨18598529519100928,[4, 0, 2, 1, 9]⟩,.terminal⟩] .done

theorem geometryR15LLRL : EfficientHigh.check ruleR15LLRL boxR15LLRL = true := by decide +kernel

theorem areaR15LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRL boxR15LLRL).symm.trans geometryR15LLRL) hit

def boxR15LLRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(-6502217158068141,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,4808072325650312)]

def ruleR15LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 6, 1, 9, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15LLRR : EfficientHigh.check ruleR15LLRR boxR15LLRR = true := by decide +kernel

theorem areaR15LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRR boxR15LLRR).symm.trans geometryR15LLRR) hit

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLR 3 hit with left | right
  · exact areaR15LLRL p w left
  · exact areaR15LLRR p w right

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 4 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-6502217158068141,-4305441243766195),(-6799241983428197,-5439393586742557),(4808072325650312,5310703407534430)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨24584159319483648,[0, 2, 1, 9, 10]⟩,.terminal⟩,⟨⟨28874905199343360,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨18598529519100928,[4, 0, 2, 1, 9]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-6502217158068141,-4305441243766195),(-6799241983428197,-5439393586742557),(5310703407534430,6315965571302666)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨24584159319483648,[0, 2, 1, 9, 10]⟩,.terminal⟩,⟨⟨28874905199343360,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨18598529519100928,[4, 0, 2, 1, 9]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (131,1738,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0131B000
