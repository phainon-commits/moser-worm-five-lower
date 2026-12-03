import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0577B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63668139768255964),(311266461089251372,318340698841279812),(0,3537118876014220),(0,1359848396685639),(-7605643021906275,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6902367389279561),(-3059658892542689,-2719696793371279),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (577,192,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(307729342213237151,308613621932240706),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01RL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01RLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01RLLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01RLLLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RLLLLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR01RLLLLL : EfficientHigh.check ruleR01RLLLLL boxR01RLLLLL = true := by decide +kernel

theorem areaR01RLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLLL boxR01RLLLLL).symm.trans geometryR01RLLLLL) hit

def boxR01RLLLLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RLLLLR : EfficientHigh.check ruleR01RLLLLR boxR01RLLLLR = true := by decide +kernel

theorem areaR01RLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLLR boxR01RLLLLR).symm.trans geometryR01RLLLLR) hit

theorem areaR01RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLLL 4 hit with left | right
  · exact areaR01RLLLLL p w left
  · exact areaR01RLLLLR p w right

def boxR01RLLLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RLLLRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLLLRL : EfficientHigh.check ruleR01RLLLRL boxR01RLLLRL = true := by decide +kernel

theorem areaR01RLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLRL boxR01RLLLRL).symm.trans geometryR01RLLLRL) hit

def boxR01RLLLRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLLLRR : EfficientHigh.check ruleR01RLLLRR boxR01RLLLRR = true := by decide +kernel

theorem areaR01RLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLRR boxR01RLLLRR).symm.trans geometryR01RLLLRR) hit

theorem areaR01RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLLR 4 hit with left | right
  · exact areaR01RLLLRL p w left
  · exact areaR01RLLLRR p w right

theorem areaR01RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLL 8 hit with left | right
  · exact areaR01RLLLL p w left
  · exact areaR01RLLLR p w right

def boxR01RLLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01RLLRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR01RLLRL : EfficientHigh.check ruleR01RLLRL boxR01RLLRL = true := by decide +kernel

theorem areaR01RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRL boxR01RLLRL).symm.trans geometryR01RLLRL) hit

def boxR01RLLRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR01RLLRR : EfficientHigh.check ruleR01RLLRR boxR01RLLRR = true := by decide +kernel

theorem areaR01RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRR boxR01RLLRR).symm.trans geometryR01RLLRR) hit

theorem areaR01RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLR 8 hit with left | right
  · exact areaR01RLLRL p w left
  · exact areaR01RLLRR p w right

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLL 3 hit with left | right
  · exact areaR01RLLL p w left
  · exact areaR01RLLR p w right

def boxR01RLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01RLRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01RLRL : FullHigh.Rule := .corner [⟨⟨30005320273011712,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨42052273764916224,[0, 9, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RLRL : EfficientHigh.check ruleR01RLRL boxR01RLRL = true := by decide +kernel

theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRL boxR01RLRL).symm.trans geometryR01RLRL) hit

def boxR01RLRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := by decide +kernel

theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRR boxR01RLRR).symm.trans geometryR01RLRR) hit

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 3 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (577,215,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8572770505469788,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(307729342213237151,308613621932240706),(7074237752028440,14148475504056880),(0,5439393586742556),(-8572770505469788,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8572770505469788,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02RL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8572770505469788,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8572770505469788,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (577,215,7,0) = some boxR02 := by native_decide

def boxR03 : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3538394640415914),(-1699810495857050,-1359848396685640),(-538180155470775,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨10145494034547712,[12, 0, 9, 2, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨61912100003380224,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (577,346,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-3713627179901109),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (577,354,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61015300611245298,61310060517579817),(325414936593308252,327183496031315362),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5803320465431111),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (577,448,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60720540704910780,61015300611245298),(325414936593308252,327183496031315362),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5784253305472735),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def boxR06L : Box := [(60720540704910780,61015300611245298),(325414936593308252,327183496031315362),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4843621399236970,-4574531321501583),(-1359848396685640,0),(-6458161865649292,-5784253305472735),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨19996891897438720,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨34515904157817856,[12, 0, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨11497704831816192,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨6047093150855168,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] (.branch (0,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(60720540704910780,61015300611245298),(325414936593308252,327183496031315362),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4574531321501583,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5784253305472735),(-1359848396685640,0),(-1076360310941549,-538180155470775)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (577,448,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (577,483,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-3336841623556486),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (577,495,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,60131020892241743),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR09L : Box := [(58951981266903670,59541501079572706),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨19754263867968000,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨21301270890527232,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨20794799120171520,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨10207260159261184,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(59541501079572706,60131020892241743),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (577,575,16,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,6189958033024885),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR10LL : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,5747818173523107),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR10LLL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(5305678314021330,5747818173523107),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit

def boxR10LLR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,5747818173523107),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR10LLRL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,5747818173523107),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR10LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LLRL : EfficientHigh.check ruleR10LLRL boxR10LLRL = true := by decide +kernel

theorem areaR10LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRL boxR10LLRL).symm.trans geometryR10LLRL) hit

def boxR10LLRR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,5747818173523107),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR10LLRRL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,5747818173523107),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR10LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLRRL : EfficientHigh.check ruleR10LLRRL boxR10LLRRL = true := by decide +kernel

theorem areaR10LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRRL boxR10LLRRL).symm.trans geometryR10LLRRL) hit

def boxR10LLRRR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,5747818173523107),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR10LLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LLRRR : EfficientHigh.check ruleR10LLRRR boxR10LLRRR = true := by decide +kernel

theorem areaR10LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRRR boxR10LLRRR).symm.trans geometryR10LLRRR) hit

theorem areaR10LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLRR 8 hit with left | right
  · exact areaR10LLRRL p w left
  · exact areaR10LLRRR p w right

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLR 3 hit with left | right
  · exact areaR10LLRL p w left
  · exact areaR10LLRR p w right

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 0 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(5747818173523107,6189958033024885),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(6189958033024885,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (577,580,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR11LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,5747818173523107),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR11LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(5305678314021330,5747818173523107),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit

def boxR11LLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,5747818173523107),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR11LLRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,5747818173523107),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR11LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done))

theorem geometryR11LLRL : EfficientHigh.check ruleR11LLRL boxR11LLRL = true := by decide +kernel

theorem areaR11LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLRL boxR11LLRL).symm.trans geometryR11LLRL) hit

def boxR11LLRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,5747818173523107),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR11LLRRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,5747818173523107),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR11LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR11LLRRL : EfficientHigh.check ruleR11LLRRL boxR11LLRRL = true := by decide +kernel

theorem areaR11LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLRRL boxR11LLRRL).symm.trans geometryR11LLRRL) hit

def boxR11LLRRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,5747818173523107),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR11LLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LLRRR : EfficientHigh.check ruleR11LLRRR boxR11LLRRR = true := by decide +kernel

theorem areaR11LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLRRR boxR11LLRRR).symm.trans geometryR11LLRRR) hit

theorem areaR11LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLRR 8 hit with left | right
  · exact areaR11LLRRL p w left
  · exact areaR11LLRRR p w right

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLR 3 hit with left | right
  · exact areaR11LLRL p w left
  · exact areaR11LLRR p w right

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(5747818173523107,6189958033024885),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(6189958033024885,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (577,580,8,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def boxR12L : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨35979489361510144,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34264393219119872,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1813711457297920,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def boxR12RL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2959990855089260),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def boxR12RLL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(0,1359848396685639),(-3229080932824647,-2959990855089260),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit

def boxR12RLR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2959990855089260),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨35979489361510144,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34264393219119872,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1813711457297920,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-2959990855089260,-2690900777353873),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨35979489361510144,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34264393219119872,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1813711457297920,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (577,581,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def boxR13L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨35979489361510144,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34264393219119872,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1813711457297920,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def boxR13RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2959990855089260),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def boxR13RLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3229080932824647,-2959990855089260),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit

def boxR13RLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2959990855089260),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨35979489361510144,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34264393219119872,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1813711457297920,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-2959990855089260,-2690900777353873),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨35979489361510144,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34264393219119872,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1813711457297920,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (577,581,8,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def boxR14L : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨35979489361510144,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34264393219119872,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1813711457297920,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def boxR14RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-3229080932824647,-2959990855089260),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def boxR14RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3229080932824647,-2959990855089260),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit

def boxR14RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2959990855089260),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨35979489361510144,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34264393219119872,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1813711457297920,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-2959990855089260,-2690900777353873),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨35979489361510144,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34264393219119872,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1813711457297920,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (577,581,10,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(1699810495857048,2039772595028458),(-2690900777353873,-2421810699618486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15L : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(1699810495857048,2039772595028458),(-2690900777353873,-2556355738486180),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(1699810495857048,1869791545442753),(-2690900777353873,-2556355738486180),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15LLL : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(1699810495857048,1869791545442753),(-2690900777353873,-2556355738486180),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15LLLL : Box := [(58951981266903670,60131020892241743),(325414936593308252,327183496031315362),(3537118876014220,7074237752028440),(1699810495857048,1869791545442753),(-2690900777353873,-2556355738486180),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15LLLL : EfficientHigh.check ruleR15LLLL boxR15LLLL = true := by decide +kernel

theorem areaR15LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLL boxR15LLLL).symm.trans geometryR15LLLL) hit

def boxR15LLLR : Box := [(58951981266903670,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,7074237752028440),(1699810495857048,1869791545442753),(-2690900777353873,-2556355738486180),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR15LLLR : EfficientHigh.check ruleR15LLLR boxR15LLLR = true := by decide +kernel

theorem areaR15LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLR boxR15LLLR).symm.trans geometryR15LLLR) hit

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLL 1 hit with left | right
  · exact areaR15LLLL p w left
  · exact areaR15LLLR p w right

def boxR15LLR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(1699810495857048,1869791545442753),(-2690900777353873,-2556355738486180),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 0 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(1869791545442753,2039772595028458),(-2690900777353873,-2556355738486180),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15LRL : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(1869791545442753,2039772595028458),(-2690900777353873,-2556355738486180),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15LRLL : Box := [(58951981266903670,60131020892241743),(325414936593308252,327183496031315362),(3537118876014220,7074237752028440),(1869791545442753,2039772595028458),(-2690900777353873,-2556355738486180),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15LRLL : EfficientHigh.check ruleR15LRLL boxR15LRLL = true := by decide +kernel

theorem areaR15LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLL boxR15LRLL).symm.trans geometryR15LRLL) hit

def boxR15LRLR : Box := [(58951981266903670,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,7074237752028440),(1869791545442753,2039772595028458),(-2690900777353873,-2556355738486180),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR15LRLR : EfficientHigh.check ruleR15LRLR boxR15LRLR = true := by decide +kernel

theorem areaR15LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLR boxR15LRLR).symm.trans geometryR15LRLR) hit

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRL 1 hit with left | right
  · exact areaR15LRLL p w left
  · exact areaR15LRLR p w right

def boxR15LRR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(1869791545442753,2039772595028458),(-2690900777353873,-2556355738486180),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 0 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(1699810495857048,2039772595028458),(-2556355738486180,-2421810699618486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3324645155189626),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨48555683862320384,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨23501910175607552,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (577,583,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0577B000
