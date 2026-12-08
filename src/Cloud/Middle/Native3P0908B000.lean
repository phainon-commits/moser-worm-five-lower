import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0908B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(339563412097365133,396157314113592655),(169781706048682566,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-43515148693940453,-21757574346970227),(-17221764975064777,0)]
def boxR00L : Box := [(0,9432317002704587),(339563412097365133,396157314113592655),(169781706048682566,198078657056796327),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-43515148693940453,-21757574346970227),(-17221764975064777,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(0,9432317002704587),(339563412097365133,396157314113592655),(198078657056796327,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-43515148693940453,-21757574346970227),(-17221764975064777,0)]
def boxR00RL : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(198078657056796327,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-43515148693940453,-21757574346970227),(-17221764975064777,0)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 5]⟩,.terminal⟩] .done
def boxR00RR : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(198078657056796327,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-43515148693940453,-21757574346970227),(-17221764975064777,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 1, 8, 4, 10]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))
def boxR01 : Box := [(0,9432317002704587),(339563412097365133,396157314113592655),(169781706048682566,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]
def boxR01L : Box := [(0,9432317002704587),(339563412097365133,396157314113592655),(169781706048682566,198078657056796327),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(0,9432317002704587),(339563412097365133,396157314113592655),(198078657056796327,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]
def boxR01RL : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(198078657056796327,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 5]⟩,.terminal⟩] .done
def boxR01RR : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(198078657056796327,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]
def boxR01RRL : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(198078657056796327,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]
def boxR01RRR : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(198078657056796327,226375608064910089),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-17221764975064777,0)]
def boxR02 : Box := [(0,9432317002704587),(339563412097365133,396157314113592655),(169781706048682566,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]
def boxR02L : Box := [(0,9432317002704587),(339563412097365133,396157314113592655),(169781706048682566,198078657056796327),(-21757574346970227,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 12, 1, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(0,9432317002704587),(339563412097365133,396157314113592655),(198078657056796327,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]
def boxR02RL : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(198078657056796327,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 5]⟩,.terminal⟩] .done
def boxR02RR : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(198078657056796327,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]
def boxR02RRL : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]
def boxR02RRR : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(198078657056796327,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(-17221764975064777,0)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 11, 6, 12, 1, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def boxR03 : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,0)]
def boxR03L : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,0)]
def boxR03LL : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR03LLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR03LLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 12, 9, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR03LR : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(-8610882487532389,0)]
def boxR03LRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(-8610882487532389,0)]
def boxR03LRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,0)]
def boxR03RL : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 12, 9, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 4, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (1,0) .done .done))) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RRR,boxR02RRR),(ruleR03LLR,boxR03LLR),(ruleR03LRR,boxR03LRR),(ruleR03RL,boxR03RL),(ruleR03RR,boxR03RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((908,40,0,0),boxR00),((908,40,1,0),boxR01),((908,40,2,0),boxR02),((908,661,0,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((908,40,0,0),boxR01RRL),((908,40,1,0),boxR01RRR),((908,40,2,0),boxR02RRL),((908,661,0,0),boxR03LLL),((908,661,1,0),boxR03LRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 908 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 908 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 908 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 908 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (908,40,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem exactR01RRL : native3View.lookup (908,40,0,0) = some boxR01RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(908,40,0,0),boxR01RRL,exactR01RRL,hit⟩
theorem exactR01RRR : native3View.lookup (908,40,1,0) = some boxR01RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(908,40,1,0),boxR01RRR,exactR01RRR,hit⟩
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (908,40,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem exactR02RRL : native3View.lookup (908,40,2,0) = some boxR02RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(908,40,2,0),boxR02RRL,exactR02RRL,hit⟩
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (908,40,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem exactR03LLL : native3View.lookup (908,661,0,0) = some boxR03LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(908,661,0,0),boxR03LLL,exactR03LLL,hit⟩
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem exactR03LRL : native3View.lookup (908,661,1,0) = some boxR03LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(908,661,1,0),boxR03LRL,exactR03LRL,hit⟩
theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (908,661,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0908B000
