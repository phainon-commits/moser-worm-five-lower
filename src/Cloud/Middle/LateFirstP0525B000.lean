import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0525B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨15588186189031424,[1, 4, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨56469407848896512,[2, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (525,101,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,17096074567402063),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-19037877553598949,-16318180760227671),(6458161865649291,8229543611820509),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5, 9]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (525,118,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02L : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02LL : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02LLL : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02LLLL : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(0,7074237752028440),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR02LLLL : EfficientHigh.check ruleR02LLLL boxR02LLLL = true := by decide +kernel

theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLL boxR02LLLL).symm.trans geometryR02LLLL) hit

def boxR02LLLR : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02LLLRL : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02LLLRL : FullHigh.Rule := .corner [⟨⟨37978129615062272,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨548961880379904,[2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨33530502542485760,[2, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LLLRL : EfficientHigh.check ruleR02LLLRL boxR02LLLRL = true := by decide +kernel

theorem areaR02LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRL boxR02LLLRL).symm.trans geometryR02LLLRL) hit

def boxR02LLLRR : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02LLLRRL : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02LLLRRLL : Box := [(16506554754733027,17096074567402063),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02LLLRRLLL : Box := [(16506554754733027,17096074567402063),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(9251909726397556,11084116728848069),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02LLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 7, 10, 1, 8, 5, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02LLLRRLLL : EfficientHigh.check ruleR02LLLRRLLL boxR02LLLRRLLL = true := by decide +kernel

theorem areaR02LLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRRLLL boxR02LLLRRLLL).symm.trans geometryR02LLLRRLLL) hit

def boxR02LLLRRLLR : Box := [(16506554754733027,17096074567402063),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(11084116728848069,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02LLLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR02LLLRRLLR : EfficientHigh.check ruleR02LLLRRLLR boxR02LLLRRLLR = true := by decide +kernel

theorem areaR02LLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRRLLR boxR02LLLRRLLR).symm.trans geometryR02LLLRRLLR) hit

theorem areaR02LLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLRRLL 6 hit with left | right
  · exact areaR02LLLRRLLL p w left
  · exact areaR02LLLRRLLR p w right

def boxR02LLLRRLR : Box := [(17096074567402063,17685594380071100),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02LLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LLLRRLR : EfficientHigh.check ruleR02LLLRRLR boxR02LLLRRLR = true := by decide +kernel

theorem areaR02LLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRRLR boxR02LLLRRLR).symm.trans geometryR02LLLRRLR) hit

theorem areaR02LLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLRRL 0 hit with left | right
  · exact areaR02LLLRRLL p w left
  · exact areaR02LLLRRLR p w right

def boxR02LLLRRR : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(9251909726397556,12916323731298582),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02LLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LLLRRR : EfficientHigh.check ruleR02LLLRRR boxR02LLLRRR = true := by decide +kernel

theorem areaR02LLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRRR boxR02LLLRRR).symm.trans geometryR02LLLRRR) hit

theorem areaR02LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLRR 7 hit with left | right
  · exact areaR02LLLRRL p w left
  · exact areaR02LLLRRR p w right

theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLR 5 hit with left | right
  · exact areaR02LLLRL p w left
  · exact areaR02LLLRR p w right

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 2 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right

def boxR02LLR : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02LLRL : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(0,7074237752028440),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR02LLRL : EfficientHigh.check ruleR02LLRL boxR02LLRL = true := by decide +kernel

theorem areaR02LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRL boxR02LLRL).symm.trans geometryR02LLRL) hit

def boxR02LLRR : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LLRR : EfficientHigh.check ruleR02LLRR boxR02LLRR = true := by decide +kernel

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

def boxR02LR : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (0,0) .done (.branch (2,0) .done .done))))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(17685594380071100,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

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

theorem source_R02 : stationaryView.lookup (525,410,7,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03L : Box := [(16506554754733027,17685594380071100),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03LL : Box := [(16506554754733027,17685594380071100),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03LLL : Box := [(16506554754733027,17685594380071100),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03LLLL : Box := [(16506554754733027,17685594380071100),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR03LLLL : EfficientHigh.check ruleR03LLLL boxR03LLLL = true := by decide +kernel

theorem areaR03LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLL boxR03LLLL).symm.trans geometryR03LLLL) hit

def boxR03LLLR : Box := [(16506554754733027,17685594380071100),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03LLLR : FullHigh.Rule := .corner [⟨⟨37970041098323456,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨549092172549376,[2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨33538460767055104,[2, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LLLR : EfficientHigh.check ruleR03LLLR boxR03LLLR = true := by decide +kernel

theorem areaR03LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLR boxR03LLLR).symm.trans geometryR03LLLR) hit

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLL 2 hit with left | right
  · exact areaR03LLLL p w left
  · exact areaR03LLLR p w right

def boxR03LLR : Box := [(16506554754733027,17685594380071100),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03LLRL : Box := [(16506554754733027,17685594380071100),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR03LLRL : EfficientHigh.check ruleR03LLRL boxR03LLRL = true := by decide +kernel

theorem areaR03LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRL boxR03LLRL).symm.trans geometryR03LLRL) hit

def boxR03LLRR : Box := [(16506554754733027,17685594380071100),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LLRR : EfficientHigh.check ruleR03LLRR boxR03LLRR = true := by decide +kernel

theorem areaR03LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRR boxR03LLRR).symm.trans geometryR03LLRR) hit

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLR 2 hit with left | right
  · exact areaR03LLRL p w left
  · exact areaR03LLRR p w right

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(16506554754733027,17685594380071100),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (0,0) .done (.branch (2,0) .done .done))))

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(17685594380071100,18864634005409174),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (525,410,12,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8630889999092959,10763603109415485),(-16318180760227671,-12077447235907534),(9120612863725107,11174092884795410),(-5439393586742557,0),(-1823888673794775,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 8, 4]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (525,410,13,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR05L : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,-6458161865649292)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def boxR05RL : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (525,522,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR06L : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195)]

def boxR06RL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,15917034942063990),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195)]

def boxR06RRL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195)]

def boxR06RRLL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195)]

def boxR06RRLLL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-5381801554707744,-4843621399236970)]

def ruleR06RRLLL : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLL : EfficientHigh.check ruleR06RRLLL boxR06RRLLL = true := by decide +kernel

theorem areaR06RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLL boxR06RRLLL).symm.trans geometryR06RRLLL) hit

def boxR06RRLLR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195)]

def boxR06RRLLRL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,1076360310941548),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195)]

def boxR06RRLLRLL : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,1076360310941548),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195)]

def ruleR06RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 3, 10, 1, 4, 5, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done .done))

theorem geometryR06RRLLRLL : EfficientHigh.check ruleR06RRLLRLL boxR06RRLLRLL = true := by decide +kernel

theorem areaR06RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRLL boxR06RRLLRLL).symm.trans geometryR06RRLLRLL) hit

def boxR06RRLLRLR : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,1076360310941548),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195)]

def ruleR06RRLLRLR : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLRLR : EfficientHigh.check ruleR06RRLLRLR boxR06RRLLRLR = true := by decide +kernel

theorem areaR06RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRLR boxR06RRLLRLR).symm.trans geometryR06RRLLRLR) hit

theorem areaR06RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRL 0 hit with left | right
  · exact areaR06RRLLRLL p w left
  · exact areaR06RRLLRLR p w right

def boxR06RRLLRR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195)]

def ruleR06RRLLRR : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLRR : EfficientHigh.check ruleR06RRLLRR boxR06RRLLRR = true := by decide +kernel

theorem areaR06RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRR boxR06RRLLRR).symm.trans geometryR06RRLLRR) hit

theorem areaR06RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLR 4 hit with left | right
  · exact areaR06RRLLRL p w left
  · exact areaR06RRLLRR p w right

theorem areaR06RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLL 8 hit with left | right
  · exact areaR06RRLLL p w left
  · exact areaR06RRLLR p w right

def boxR06RRLR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195)]

def ruleR06RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLR : EfficientHigh.check ruleR06RRLR boxR06RRLR = true := by decide +kernel

theorem areaR06RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLR boxR06RRLR).symm.trans geometryR06RRLR) hit

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRL 5 hit with left | right
  · exact areaR06RRLL p w left
  · exact areaR06RRLR p w right

def boxR06RRR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (525,534,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def boxR07L : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-6458161865649292,-5381801554707744)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-5381801554707744,-4305441243766195)]

def boxR07RL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(14148475504056880,15917034942063990),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-5381801554707744,-4305441243766195)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-5381801554707744,-4305441243766195)]

def boxR07RRL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-5381801554707744,-4305441243766195)]

def boxR07RRLL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-5381801554707744,-4305441243766195)]

def boxR07RRLLL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-5381801554707744,-4843621399236970)]

def ruleR07RRLLL : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLLL : EfficientHigh.check ruleR07RRLLL boxR07RRLLL = true := by decide +kernel

theorem areaR07RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLL boxR07RRLLL).symm.trans geometryR07RRLLL) hit

def boxR07RRLLR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-4843621399236970,-4305441243766195)]

def boxR07RRLLRL : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,1076360310941548),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-4843621399236970,-4305441243766195)]

def boxR07RRLLRLL : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,1076360310941548),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-4843621399236970,-4305441243766195)]

def ruleR07RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 4, 5, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07RRLLRLL : EfficientHigh.check ruleR07RRLLRLL boxR07RRLLRLL = true := by decide +kernel

theorem areaR07RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLRLL boxR07RRLLRLL).symm.trans geometryR07RRLLRLL) hit

def boxR07RRLLRLR : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,1076360310941548),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-4843621399236970,-4305441243766195)]

def ruleR07RRLLRLR : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLLRLR : EfficientHigh.check ruleR07RRLLRLR boxR07RRLLRLR = true := by decide +kernel

theorem areaR07RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLRLR boxR07RRLLRLR).symm.trans geometryR07RRLLRLR) hit

theorem areaR07RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLLRL 0 hit with left | right
  · exact areaR07RRLLRLL p w left
  · exact areaR07RRLLRLR p w right

def boxR07RRLLRR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-4843621399236970,-4305441243766195)]

def ruleR07RRLLRR : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLLRR : EfficientHigh.check ruleR07RRLLRR boxR07RRLLRR = true := by decide +kernel

theorem areaR07RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLRR boxR07RRLLRR).symm.trans geometryR07RRLLRR) hit

theorem areaR07RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLLR 4 hit with left | right
  · exact areaR07RRLLRL p w left
  · exact areaR07RRLLRR p w right

theorem areaR07RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLL 8 hit with left | right
  · exact areaR07RRLLL p w left
  · exact areaR07RRLLR p w right

def boxR07RRLR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-5381801554707744,-4305441243766195)]

def ruleR07RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 7, 10, 1, 8, 4, 5, 0]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07RRLR : EfficientHigh.check ruleR07RRLR boxR07RRLR = true := by decide +kernel

theorem areaR07RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLR boxR07RRLR).symm.trans geometryR07RRLR) hit

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRL 5 hit with left | right
  · exact areaR07RRLL p w left
  · exact areaR07RRLR p w right

def boxR07RRR : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-5381801554707744,-4305441243766195)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨29012998829378048,[4, 0, 9, 3, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43044595208549888,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (525,534,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(10611356628042660,12379916066049770),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098)]

def boxR08RL : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-3229080932824647,-2690900777353873)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-2690900777353873,-2152720621883098)]

def boxR08RRL : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(12379916066049770,13264195785053325),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-2690900777353873,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(13264195785053325,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-2690900777353873,-2152720621883098)]

def boxR08RRRL : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(13264195785053325,14148475504056880),(-21757574346970227,-19037877553598949),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-2690900777353873,-2152720621883098)]

def boxR08RRRLL : Box := [(9432317002704587,11790396253380733),(325414936593308252,332489174345336692),(13264195785053325,14148475504056880),(-21757574346970227,-19037877553598949),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-2690900777353873,-2152720621883098)]

def ruleR08RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLL : EfficientHigh.check ruleR08RRRLL boxR08RRRLL = true := by decide +kernel

theorem areaR08RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLL boxR08RRRLL).symm.trans geometryR08RRRLL) hit

def boxR08RRRLR : Box := [(11790396253380733,14148475504056880),(325414936593308252,332489174345336692),(13264195785053325,14148475504056880),(-21757574346970227,-19037877553598949),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-2690900777353873,-2152720621883098)]

def ruleR08RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLR : EfficientHigh.check ruleR08RRRLR boxR08RRRLR = true := by decide +kernel

theorem areaR08RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLR boxR08RRRLR).symm.trans geometryR08RRRLR) hit

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRL 0 hit with left | right
  · exact areaR08RRRLL p w left
  · exact areaR08RRRLR p w right

def boxR08RRRR : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(13264195785053325,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-2690900777353873,-2152720621883098)]

def ruleR08RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRR : EfficientHigh.check ruleR08RRRR boxR08RRRR = true := by decide +kernel

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRR boxR08RRRR).symm.trans geometryR08RRRR) hit

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 3 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (525,693,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,6918146561221987),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(-1983504891500070,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (525,1163,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(0,9432317002704587),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(0,9432317002704587),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-1076360310941549,0)]

def boxR10RL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-1076360310941549,0)]

def boxR10RRL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-1076360310941549,-538180155470775)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-538180155470775,0)]

def boxR10RRRL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-538180155470775,0)]

def boxR10RRRLL : Box := [(0,9432317002704587),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-538180155470775,0)]

def ruleR10RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRLL : EfficientHigh.check ruleR10RRRLL boxR10RRRLL = true := by decide +kernel

theorem areaR10RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLL boxR10RRRLL).symm.trans geometryR10RRRLL) hit

def boxR10RRRLR : Box := [(0,9432317002704587),(316572139403272702,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-538180155470775,0)]

def boxR10RRRLRL : Box := [(0,9432317002704587),(316572139403272702,318340698841279812),(10611356628042660,12379916066049770),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-538180155470775,0)]

def ruleR10RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRLRL : EfficientHigh.check ruleR10RRRLRL boxR10RRRLRL = true := by decide +kernel

theorem areaR10RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRL boxR10RRRLRL).symm.trans geometryR10RRRLRL) hit

def boxR10RRRLRR : Box := [(0,9432317002704587),(316572139403272702,318340698841279812),(12379916066049770,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-538180155470775,0)]

def ruleR10RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 5, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR10RRRLRR : EfficientHigh.check ruleR10RRRLRR boxR10RRRLRR = true := by decide +kernel

theorem areaR10RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRR boxR10RRRLRR).symm.trans geometryR10RRRLRR) hit

theorem areaR10RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRLR 2 hit with left | right
  · exact areaR10RRRLRL p w left
  · exact areaR10RRRLRR p w right

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRL 1 hit with left | right
  · exact areaR10RRRLL p w left
  · exact areaR10RRRLR p w right

def boxR10RRRR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(-538180155470775,0)]

def ruleR10RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 5, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRR : EfficientHigh.check ruleR10RRRR boxR10RRRR = true := by decide +kernel

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRR boxR10RRRR).symm.trans geometryR10RRRR) hit

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 3 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (525,1163,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(2067266800537577,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done))))

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (525,1229,12,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(1183499144636841,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (525,1229,15,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 9, 2, 10]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨57075977759380224,[1, 4, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨3307787653350400,[10, 1, 8, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨11673828625197312,[10, 1, 8, 5, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (525,1263,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(3120439698293661,4305441243766194),(-14856931295915993,-10878787173485114),(6652166128957306,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (525,1287,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15L : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LLL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LLLL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LLLLL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LLLLLL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LLLLLL : EfficientHigh.check ruleR15LLLLLL boxR15LLLLLL = true := by decide +kernel

theorem areaR15LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLLLL boxR15LLLLLL).symm.trans geometryR15LLLLLL) hit

def boxR15LLLLLR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LLLLLRL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LLLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR15LLLLLRL : EfficientHigh.check ruleR15LLLLLRL boxR15LLLLLRL = true := by decide +kernel

theorem areaR15LLLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLLLRL boxR15LLLLLRL).symm.trans geometryR15LLLLLRL) hit

def boxR15LLLLLRR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LLLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LLLLLRR : EfficientHigh.check ruleR15LLLLLRR boxR15LLLLLRR = true := by decide +kernel

theorem areaR15LLLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLLLRR boxR15LLLLLRR).symm.trans geometryR15LLLLLRR) hit

theorem areaR15LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLLLR 6 hit with left | right
  · exact areaR15LLLLLRL p w left
  · exact areaR15LLLLLRR p w right

theorem areaR15LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLLL 5 hit with left | right
  · exact areaR15LLLLLL p w left
  · exact areaR15LLLLLR p w right

def boxR15LLLLR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LLLLR : EfficientHigh.check ruleR15LLLLR boxR15LLLLR = true := by decide +kernel

theorem areaR15LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLLR boxR15LLLLR).symm.trans geometryR15LLLLR) hit

theorem areaR15LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLL 3 hit with left | right
  · exact areaR15LLLLL p w left
  · exact areaR15LLLLR p w right

def boxR15LLLR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR15LLLR : EfficientHigh.check ruleR15LLLR boxR15LLLR = true := by decide +kernel

theorem areaR15LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLR boxR15LLLR).symm.trans geometryR15LLLR) hit

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLL 7 hit with left | right
  · exact areaR15LLLL p w left
  · exact areaR15LLLR p w right

def boxR15LLR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LLRL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LLRLL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LLRLLL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(6996342021120065,7534522176590839),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LLRLLL : EfficientHigh.check ruleR15LLRLLL boxR15LLRLLL = true := by decide +kernel

theorem areaR15LLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRLLL boxR15LLRLLL).symm.trans geometryR15LLRLLL) hit

def boxR15LLRLLR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(6996342021120065,7534522176590839),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LLRLLRL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(6996342021120065,7534522176590839),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15LLRLLRL : EfficientHigh.check ruleR15LLRLLRL boxR15LLRLLRL = true := by decide +kernel

theorem areaR15LLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRLLRL boxR15LLRLLRL).symm.trans geometryR15LLRLLRL) hit

def boxR15LLRLLRR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(6996342021120065,7534522176590839),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LLRLLRR : EfficientHigh.check ruleR15LLRLLRR boxR15LLRLLRR = true := by decide +kernel

theorem areaR15LLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRLLRR boxR15LLRLLRR).symm.trans geometryR15LLRLLRR) hit

theorem areaR15LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRLLR 6 hit with left | right
  · exact areaR15LLRLLRL p w left
  · exact areaR15LLRLLRR p w right

theorem areaR15LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRLL 5 hit with left | right
  · exact areaR15LLRLLL p w left
  · exact areaR15LLRLLR p w right

def boxR15LLRLR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LLRLR : EfficientHigh.check ruleR15LLRLR boxR15LLRLR = true := by decide +kernel

theorem areaR15LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRLR boxR15LLRLR).symm.trans geometryR15LLRLR) hit

theorem areaR15LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRL 3 hit with left | right
  · exact areaR15LLRLL p w left
  · exact areaR15LLRLR p w right

def boxR15LLRR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 5, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LLRR : EfficientHigh.check ruleR15LLRR boxR15LLRR = true := by decide +kernel

theorem areaR15LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRR boxR15LLRR).symm.trans geometryR15LLRR) hit

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLR 7 hit with left | right
  · exact areaR15LLRL p w left
  · exact areaR15LLRR p w right

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 4 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LRL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LRLL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LRLLL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LRLLLL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8072702332061613),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LRLLLL : EfficientHigh.check ruleR15LRLLLL boxR15LRLLLL = true := by decide +kernel

theorem areaR15LRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLLLL boxR15LRLLLL).symm.trans geometryR15LRLLLL) hit

def boxR15LRLLLR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8072702332061613),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR15LRLLLR : EfficientHigh.check ruleR15LRLLLR boxR15LRLLLR = true := by decide +kernel

theorem areaR15LRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLLLR boxR15LRLLLR).symm.trans geometryR15LRLLLR) hit

theorem areaR15LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLLL 5 hit with left | right
  · exact areaR15LRLLLL p w left
  · exact areaR15LRLLLR p w right

def boxR15LRLLR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LRLLRL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8072702332061613),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15LRLLRL : EfficientHigh.check ruleR15LRLLRL boxR15LRLLRL = true := by decide +kernel

theorem areaR15LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLLRL boxR15LRLLRL).symm.trans geometryR15LRLLRL) hit

def boxR15LRLLRR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8072702332061613),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LRLLRRL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8072702332061613),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRLLRRL : EfficientHigh.check ruleR15LRLLRRL boxR15LRLLRRL = true := by decide +kernel

theorem areaR15LRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLLRRL boxR15LRLLRRL).symm.trans geometryR15LRLLRRL) hit

def boxR15LRLLRRR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8072702332061613),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done .done))

theorem geometryR15LRLLRRR : EfficientHigh.check ruleR15LRLLRRR boxR15LRLLRRR = true := by decide +kernel

theorem areaR15LRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLLRRR boxR15LRLLRRR).symm.trans geometryR15LRLLRRR) hit

theorem areaR15LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLLRR 6 hit with left | right
  · exact areaR15LRLLRRL p w left
  · exact areaR15LRLLRRR p w right

theorem areaR15LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLLR 5 hit with left | right
  · exact areaR15LRLLRL p w left
  · exact areaR15LRLLRR p w right

theorem areaR15LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLL 3 hit with left | right
  · exact areaR15LRLLL p w left
  · exact areaR15LRLLR p w right

def boxR15LRLR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15LRLR : EfficientHigh.check ruleR15LRLR boxR15LRLR = true := by decide +kernel

theorem areaR15LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLR boxR15LRLR).symm.trans geometryR15LRLR) hit

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRL 7 hit with left | right
  · exact areaR15LRLL p w left
  · exact areaR15LRLR p w right

def boxR15LRR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LRRL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LRRLL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LRRLLL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8072702332061613,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 2, 9, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LRRLLL : EfficientHigh.check ruleR15LRRLLL boxR15LRRLLL = true := by decide +kernel

theorem areaR15LRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRRLLL boxR15LRRLLL).symm.trans geometryR15LRRLLL) hit

def boxR15LRRLLR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8072702332061613,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LRRLLR : EfficientHigh.check ruleR15LRRLLR boxR15LRRLLR = true := by decide +kernel

theorem areaR15LRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRRLLR boxR15LRRLLR).symm.trans geometryR15LRRLLR) hit

theorem areaR15LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRRLL 5 hit with left | right
  · exact areaR15LRRLLL p w left
  · exact areaR15LRRLLR p w right

def boxR15LRRLR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LRRLRL : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 9, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15LRRLRL : EfficientHigh.check ruleR15LRRLRL boxR15LRRLRL = true := by decide +kernel

theorem areaR15LRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRRLRL boxR15LRRLRL).symm.trans geometryR15LRRLRL) hit

def boxR15LRRLRR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LRRLRR : FullHigh.Rule := .corner [⟨⟨59355587378185216,[0, 9, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨12702006659742720,[0, 9, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LRRLRR : EfficientHigh.check ruleR15LRRLRR boxR15LRRLRR = true := by decide +kernel

theorem areaR15LRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRRLRR boxR15LRRLRR).symm.trans geometryR15LRRLRR) hit

theorem areaR15LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRRLR 5 hit with left | right
  · exact areaR15LRRLRL p w left
  · exact areaR15LRRLRR p w right

theorem areaR15LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRRL 3 hit with left | right
  · exact areaR15LRRLL p w left
  · exact areaR15LRRLR p w right

def boxR15LRRR : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15LRRR : EfficientHigh.check ruleR15LRRR boxR15LRRR = true := by decide +kernel

theorem areaR15LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRRR boxR15LRRR).symm.trans geometryR15LRRR) hit

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRR 7 hit with left | right
  · exact areaR15LRRL p w left
  · exact areaR15LRRR p w right

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 4 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(17685594380071100,18864634005409174),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (525,1420,9,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0525B000
