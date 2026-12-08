import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0139B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(0,14148475504056880),(198078657056796327,212227132560853208),(-24477271140341506,-23117422743655867),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(-2452199188464130,0),(-10878787173485114,-5485418213206461),(3010243460883339,5534998881936140)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 12, 1, 7, 10]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01 : Box := [(61310060517579817,63668139768255964),(0,14148475504056880),(198078657056796327,212227132560853208),(-24477271140341506,-23117422743655867),(2152720621883097,3229080932824645),(-21757574346970227,-16318180760227671),(-3899055148366731,0),(-10878787173485114,-5475520382089412),(3010029449829046,5539422497634128)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR02 : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326926093968159,0),(-10878787173485114,-5439393586742557),(855206907927863,7295319066846594)]
def boxR02L : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326926093968159,0),(-10878787173485114,-5439393586742557),(855206907927863,7295319066846594)]
def boxR02LL : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(-5326926093968159,0),(-10878787173485114,-5439393586742557),(855206907927863,7295319066846594)]
def boxR02LLL : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-23117422743655867),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(-5326926093968159,0),(-10878787173485114,-5439393586742557),(855206907927863,7295319066846594)]
def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 12, 1, 10]⟩,(.rotate 1 .terminal)⟩] .done
def boxR02LLR : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-23117422743655867,-21757574346970227),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(-5326926093968159,0),(-10878787173485114,-5439393586742557),(855206907927863,7295319066846594)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done
def boxR02LR : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(3229080932824645,4305441243766194),(-21757574346970227,-10878787173485114),(-5326926093968159,0),(-10878787173485114,-5439393586742557),(855206907927863,7295319066846594)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done
def boxR02R : Box := [(63668139768255964,66026219018932111),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326926093968159,0),(-10878787173485114,-5439393586742557),(855206907927863,7295319066846594)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done
def boxR03 : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326943387790728,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR03L : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326943387790728,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR03LL : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(-5326943387790728,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR03LLL : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-23117422743655867),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(-5326943387790728,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 7]⟩,.terminal⟩] .done
def boxR03LLR : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-23117422743655867,-21757574346970227),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(-5326943387790728,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done
def boxR03LR : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(3229080932824645,4305441243766194),(-21757574346970227,-10878787173485114),(-5326943387790728,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done
def boxR03R : Box := [(63668139768255964,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326943387790728,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done
def boxR04 : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326900153234306,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR04L : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326900153234306,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LL : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(-5326900153234306,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LLL : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-23117422743655867),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(-5326900153234306,0),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 7]⟩,.terminal⟩] .done
def boxR04LLR : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-23117422743655867,-21757574346970227),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(-5326900153234306,0),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done
def boxR04LR : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(3229080932824645,4305441243766194),(-21757574346970227,-10878787173485114),(-5326900153234306,0),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done
def boxR04R : Box := [(63668139768255964,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326900153234306,0),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02LLL,boxR02LLL),(ruleR02LLR,boxR02LLR),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03LLL,boxR03LLL),(ruleR03LLR,boxR03LLR),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04LLL,boxR04LLL),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((139,353,0,0),boxR00),((139,353,1,0),boxR01),((139,353,3,0),boxR02),((139,353,6,0),boxR03),((139,353,7,0),boxR04)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 139 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 139 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (139,353,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (139,353,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (139,353,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (139,353,6,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (139,353,7,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
end FifthStrict.CloudMiddle.LateFirstP0139B000
