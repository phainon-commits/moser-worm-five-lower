import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0467B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(0,10878787173485113),(0,2152720621883097)]
def boxR00L : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,2152720621883097)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 12, 9, 1, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 6]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(0,10878787173485113),(0,2152720621883097)]
def boxR01L : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,2152720621883097)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 12, 9, 1, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR01R : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 12, 9, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(0,2152720621883097)]
def boxR02L : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,2152720621883097)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 10]⟩,.terminal⟩] .done
def boxR02R : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)]
def boxR02RL : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)]
def boxR02RLL : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)]
def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 1, 6, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02RLR : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)]
def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done) .done)
def boxR02RR : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 1, 5, 6, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)
def boxR03 : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(0,2152720621883097)]
def boxR03L : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,2152720621883097)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 10]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 12, 9, 1, 5, 6, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal (.cut 3 7 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (1,0) .done .done) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02RLL,boxR02RLL),(ruleR02RLR,boxR02RLR),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03R,boxR03R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((467,56,0,0),boxR00),((467,56,1,0),boxR01),((467,56,2,0),boxR02),((467,56,3,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart hybridView 467 batchLook_hybridView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 467 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (467,56,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (467,56,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)
theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (467,56,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (467,56,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0467B000
