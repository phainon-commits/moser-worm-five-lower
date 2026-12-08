import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0273B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]
def boxR00L : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]
def boxR00RL : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR00RR : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def boxR00RRL : Box := [(56593902016227524,58951981266903670),(198078657056796327,205152894808824767),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done
def boxR00RRR : Box := [(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def boxR01 : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]
def boxR01L : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (1,0) .done .done)))
def boxR02 : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]
def boxR02L : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 4]⟩,(.cut 3 7 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 5, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def boxR03 : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]
def boxR03L : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR03R : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]
def boxR03RL : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def boxR03RRL : Box := [(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def boxR03RRR : Box := [(56593902016227524,58951981266903670),(219301370312881648,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done
def boxR04 : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]
def boxR04L : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done
def boxR04R : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 5, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RRL,boxR00RRL),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03RL,boxR03RL),(ruleR03RRR,boxR03RRR),(ruleR04L,boxR04L),(ruleR04R,boxR04R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((273,98,1,0),boxR00),((273,98,2,0),boxR01),((273,98,3,0),boxR02),((273,98,4,0),boxR03),((273,98,5,0),boxR04)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((273,98,0,0),boxR00RRR),((273,98,1,0),boxR03RRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 273 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 273 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 273 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 273 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)
theorem exactR00RRR : native3View.lookup (273,98,0,0) = some boxR00RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(273,98,0,0),boxR00RRR,exactR00RRR,hit⟩
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (273,98,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (273,98,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (273,98,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)
theorem exactR03RRL : native3View.lookup (273,98,1,0) = some boxR03RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(273,98,1,0),boxR03RRL,exactR03RRL,hit⟩
theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (273,98,4,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (273,98,5,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
end FifthStrict.CloudMiddle.Native3P0273B001
