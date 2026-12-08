import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0019B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,-375488519651940),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]
def boxR00L : Box := [(56593902016227524,66026219018932111),(81353734148327062,82238013867330617),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,-375488519651940),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,-375488519651940),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]
def boxR00RL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,-375488519651940),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(0,2719696793371278),(0,4305441243766194)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR00RR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,-375488519651940),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-2959990855089260,-2690900777353873),(0,2719696793371278),(0,2152720621883097)]
def boxR01L : Box := [(56593902016227524,61310060517579817),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-2959990855089260,-2690900777353873),(0,2719696793371278),(0,2152720621883097)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR01R : Box := [(61310060517579817,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-2959990855089260,-2690900777353873),(0,2719696793371278),(0,2152720621883097)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 3, 7, 4, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done
def boxR02 : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-2906868195324648,0),(-10878787173485114,-6227927764634946),(-3229080932824647,-2690900777353873),(0,2719696793371278),(0,3183993775659174)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(0,2719696793371278),(0,3617706272445641)]
def boxR03L : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-10878787173485114,-8159090380113836),(-3767261088295421,-3229080932824647),(0,2719696793371278),(0,3617706272445641)]
def boxR03LL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-10878787173485114,-8159090380113836),(-3767261088295421,-3498171010560034),(0,2719696793371278),(0,3617706272445641)]
def boxR03LLL : Box := [(56593902016227524,61310060517579817),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-10878787173485114,-8159090380113836),(-3767261088295421,-3498171010560034),(0,2719696793371278),(0,3617706272445641)]
def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR03LLR : Box := [(61310060517579817,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-10878787173485114,-8159090380113836),(-3767261088295421,-3498171010560034),(0,2719696793371278),(0,3617706272445641)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR03LR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-10878787173485114,-8159090380113836),(-3498171010560034,-3229080932824647),(0,2719696793371278),(0,3617706272445641)]
def boxR03LRL : Box := [(56593902016227524,61310060517579817),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-10878787173485114,-8159090380113836),(-3498171010560034,-3229080932824647),(0,2719696793371278),(0,3617706272445641)]
def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR03LRR : Box := [(61310060517579817,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-10878787173485114,-8159090380113836),(-3498171010560034,-3229080932824647),(0,2719696793371278),(0,3617706272445641)]
def boxR03LRRL : Box := [(61310060517579817,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-10878787173485114,-8159090380113836),(-3498171010560034,-3229080932824647),(0,2719696793371278),(0,1808853136222820)]
def ruleR03LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR03LRRR : Box := [(61310060517579817,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-10878787173485114,-8159090380113836),(-3498171010560034,-3229080932824647),(0,2719696793371278),(1808853136222820,3617706272445641)]
def ruleR03LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-8159090380113836,-5439393586742557),(-3767261088295421,-3229080932824647),(0,2719696793371278),(0,3617706272445641)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4065096741732388,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-3767261088295421),(0,2719696793371278),(0,3983918818017079)]
def boxR04L : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4065096741732388,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(0,2719696793371278),(0,3983918818017079)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR04R : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4065096741732388,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(0,2719696793371278),(0,3983918818017079)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02,boxR02),(ruleR03LLL,boxR03LLL),(ruleR03LLR,boxR03LLR),(ruleR03LRL,boxR03LRL),(ruleR03LRRL,boxR03LRRL),(ruleR03LRRR,boxR03LRRR),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR04R,boxR04R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((19,95,3,0),boxR00),((19,102,0,0),boxR01),((19,102,3,0),boxR02),((19,102,4,0),boxR03),((19,102,5,0),boxR04)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 19 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 19 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (19,95,3,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (19,102,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (19,102,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit
theorem geometryR03LRRL : EfficientHigh.check ruleR03LRRL boxR03LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRL boxR03LRRL).symm.trans geometryR03LRRL) hit
theorem geometryR03LRRR : EfficientHigh.check ruleR03LRRR boxR03LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRR boxR03LRRR).symm.trans geometryR03LRRR) hit
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRR 8 hit with left | right
  · exact areaR03LRRL p w left
  · exact areaR03LRRR p w right
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 0 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (19,102,4,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (19,102,5,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
end FifthStrict.CloudMiddle.LateFirstP0019B000
