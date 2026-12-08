import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0129B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-4305441243766195,0)]
def boxR00L : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-16318180760227671,-14958332363542032),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-4305441243766195,0)]
def boxR00LL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-16318180760227671,-15638256561884852),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-4305441243766195,0)]
def boxR00LLL : Box := [(66026219018932111,68384298269608258),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-16318180760227671,-15638256561884852),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-4305441243766195,0)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨35887849063467264,[11, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨17231066139131904,[11, 2, 1, 3, 10]⟩,.terminal⟩,⟨⟨4219781813698816,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨14718897021629952,[2, 1, 3, 4, 10, 11]⟩,.terminal⟩] .done
def boxR00LLR : Box := [(68384298269608258,70742377520284405),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-16318180760227671,-15638256561884852),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-4305441243766195,0)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨35500943989996544,[11, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨20331157904726016,[11, 2, 1, 3, 10]⟩,.terminal⟩,⟨⟨3156097431553536,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13069394711651840,[2, 1, 3, 4, 10, 11]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,1) .done .done))
def boxR00LR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-15638256561884852,-14958332363542032),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-4305441243766195,0)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨35500943989996544,[11, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨20331157904726016,[11, 2, 1, 3, 10]⟩,.terminal⟩,⟨⟨3156097431553536,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13069394711651840,[2, 1, 3, 4, 10, 11]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-4305441243766195,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨35500943989996544,[11, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨20331157904726016,[11, 2, 1, 3, 10]⟩,.terminal⟩,⟨⟨3156097431553536,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨13069394711651840,[2, 1, 3, 4, 10, 11]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-7315638587789350,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-3603268812904201),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 1, 7, 8, 10]⟩,.terminal⟩] .done
def boxR02 : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-13046249337956490,-8610882487532389),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 1, 7, 10]⟩,.terminal⟩] .done
def boxR03 : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-7534522176590841,-6458161865649292),(-21280609999938434,-16318180760227671),(-8610882487532389,-6078010499087156),(-5439393586742557,-2719696793371279),(-2116712000990464,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨61315482198704896,[12, 1, 4, 0, 5, 2]⟩,.terminal⟩,⟨⟨10742111839223040,[12, 1, 8, 0, 5, 2]⟩,.terminal⟩] .done
def boxR04 : Box := [(56593902016227524,58951981266903670),(0,7074237752028440),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8477378500754558,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def boxR04L : Box := [(56593902016227524,57772941641565597),(0,7074237752028440),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8477378500754558,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(57772941641565597,58951981266903670),(0,7074237752028440),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8477378500754558,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def boxR04RL : Box := [(57772941641565597,58951981266903670),(0,7074237752028440),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8477378500754558,-6391409872260377),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 12, 1, 8, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)
def boxR04RR : Box := [(57772941641565597,58951981266903670),(0,7074237752028440),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6391409872260377,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR05 : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-7125877796194228,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4740393851746054),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def boxR05L : Box := [(56593902016227524,57772941641565597),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-7125877796194228,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4740393851746054),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR05R : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-7125877796194228,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4740393851746054),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def boxR05RL : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-7125877796194228,-5715659519980212),(-16318180760227671,-10878787173485114),(-8610882487532389,-4740393851746054),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 7, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,0) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done))) .done)
def boxR05RR : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5715659519980212,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4740393851746054),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LLR,boxR00LLR),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04L,boxR04L),(ruleR04RL,boxR04RL),(ruleR04RR,boxR04RR),(ruleR05L,boxR05L),(ruleR05RL,boxR05RL),(ruleR05RR,boxR05RR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((129,1026,0,0),boxR00),((129,1026,5,0),boxR01),((129,1026,8,0),boxR02),((129,1305,0,0),boxR03),((129,1305,4,0),boxR04),((129,1305,8,0),boxR05)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 129 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 129 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 0 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (129,1026,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (129,1026,5,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (129,1026,8,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (129,1305,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (129,1305,4,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit
theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit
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
theorem source_R05 : stationaryView.lookup (129,1305,8,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
end FifthStrict.CloudMiddle.LateFirstP0129B000
