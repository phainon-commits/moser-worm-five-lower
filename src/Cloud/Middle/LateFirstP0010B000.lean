import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0010B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(3229080932824645,3767261088295419),(-21757574346970227,-19037877553598949),(-2144516864801879,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (10,198,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2690900777353871,3229080932824645),(-21757574346970227,-19037877553598949),(-2521338449943522,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (10,198,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2152720621883097,2690900777353871),(-21757574346970227,-19037877553598949),(-2886003918970966,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (10,198,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LL : Box := [(66026219018932111,68384298269608258),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LLL : Box := [(66026219018932111,68384298269608258),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LLLL : Box := [(66026219018932111,68384298269608258),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03LLLL : EfficientHigh.check ruleR03LLLL boxR03LLLL = true := by decide +kernel

theorem areaR03LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLL boxR03LLLL).symm.trans geometryR03LLLL) hit

def boxR03LLLR : Box := [(66026219018932111,68384298269608258),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03LLLR : EfficientHigh.check ruleR03LLLR boxR03LLLR = true := by decide +kernel

theorem areaR03LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLR boxR03LLLR).symm.trans geometryR03LLLR) hit

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLL 1 hit with left | right
  · exact areaR03LLLL p w left
  · exact areaR03LLLR p w right

def boxR03LLR : Box := [(66026219018932111,68384298269608258),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨64303548797150976,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨7754045240776960,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(68384298269608258,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨64303548797150976,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨7754045240776960,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨64303548797150976,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨7754045240776960,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (10,237,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4165808038039498),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,2082904019019749),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(66026219018932111,68384298269608258),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,2082904019019749),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLL : Box := [(66026219018932111,68384298269608258),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,1041452009509874),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLLL : Box := [(66026219018932111,68384298269608258),(14148475504056880,21222713256085320),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,1041452009509874),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLLLL : Box := [(66026219018932111,67205258644270184),(14148475504056880,21222713256085320),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,1041452009509874),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLLLL : FullHigh.Rule := .corner [⟨⟨62477439860510976,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨9580154177416960,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR04LLLLL : EfficientHigh.check ruleR04LLLLL boxR04LLLLL = true := by decide +kernel

theorem areaR04LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLLL boxR04LLLLL).symm.trans geometryR04LLLLL) hit

def boxR04LLLLR : Box := [(67205258644270184,68384298269608258),(14148475504056880,21222713256085320),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,1041452009509874),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLLLR : FullHigh.Rule := .corner [⟨⟨64303548797150976,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨7754045240776960,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR04LLLLR : EfficientHigh.check ruleR04LLLLR boxR04LLLLR = true := by decide +kernel

theorem areaR04LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLLR boxR04LLLLR).symm.trans geometryR04LLLLR) hit

theorem areaR04LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLL 0 hit with left | right
  · exact areaR04LLLLL p w left
  · exact areaR04LLLLR p w right

def boxR04LLLR : Box := [(66026219018932111,68384298269608258),(21222713256085320,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,1041452009509874),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLLRL : Box := [(66026219018932111,67205258644270184),(21222713256085320,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,1041452009509874),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLLRL : FullHigh.Rule := .corner [⟨⟨62477439860510976,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨9580154177416960,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR04LLLRL : EfficientHigh.check ruleR04LLLRL boxR04LLLRL = true := by decide +kernel

theorem areaR04LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRL boxR04LLLRL).symm.trans geometryR04LLLRL) hit

def boxR04LLLRR : Box := [(67205258644270184,68384298269608258),(21222713256085320,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,1041452009509874),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLLRR : FullHigh.Rule := .corner [⟨⟨64303548797150976,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨7754045240776960,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR04LLLRR : EfficientHigh.check ruleR04LLLRR boxR04LLLRR = true := by decide +kernel

theorem areaR04LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRR boxR04LLLRR).symm.trans geometryR04LLLRR) hit

theorem areaR04LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLR 0 hit with left | right
  · exact areaR04LLLRL p w left
  · exact areaR04LLLRR p w right

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLL 1 hit with left | right
  · exact areaR04LLLL p w left
  · exact areaR04LLLR p w right

def boxR04LLR : Box := [(66026219018932111,68384298269608258),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(1041452009509874,2082904019019749),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨64303548797150976,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨7754045240776960,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 4 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(68384298269608258,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,2082904019019749),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨64303548797150976,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨7754045240776960,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(2082904019019749,4165808038039498),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨64303548797150976,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨7754045240776960,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (10,237,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨55247098745357568,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨16810495292570368,[4, 5, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨64303548797150976,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨7754045240776960,[4, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (10,237,3,0) = some boxR05 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0010B000
