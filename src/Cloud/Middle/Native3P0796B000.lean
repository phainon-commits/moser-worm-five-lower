import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0796B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,21757574346970226),(-17221764975064777,0)]
def boxR00L : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,21757574346970226),(-17221764975064777,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,21757574346970226),(-17221764975064777,0)]
def boxR00RL : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,10878787173485113),(-17221764975064777,0)]
def boxR00RLL : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,10878787173485113),(-17221764975064777,0)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 11, 4, 5]⟩,.terminal⟩] .done
def boxR00RLR : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,10878787173485113),(-17221764975064777,0)]
def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 11, 4, 5]⟩,.terminal⟩] .done
def boxR00RR : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 11, 4, 5]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-21757574346970227,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,21757574346970226),(-17221764975064777,0)]
def boxR01L : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,21757574346970226),(-17221764975064777,0)]
def boxR01LL : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,10878787173485113),(-17221764975064777,0)]
def boxR01LLL : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,10878787173485113),(-17221764975064777,0)]
def boxR01LLR : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,10878787173485113),(-17221764975064777,0)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 9, 10, 1, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)
def boxR01R : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-10878787173485114,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,21757574346970226),(-17221764975064777,0)]
def boxR01RL : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-10878787173485114,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,10878787173485113),(-17221764975064777,0)]
def boxR01RLL : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,10878787173485113),(-17221764975064777,0)]
def boxR01RLR : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-10878787173485114,0),(8610882487532388,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,10878787173485113),(-17221764975064777,0)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 9, 10, 11, 1, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR01RR : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-10878787173485114,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)
def boxR02 : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(28296951008113761,56593902016227522),(-21757574346970227,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,21757574346970226),(-17221764975064777,0)]
def boxR02L : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,21757574346970226),(-17221764975064777,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 9, 1, 11, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(28296951008113761,56593902016227522),(-10878787173485114,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,21757574346970226),(-17221764975064777,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 9, 1, 11, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RLL,boxR00RLL),(ruleR00RLR,boxR00RLR),(ruleR00RR,boxR00RR),(ruleR01LLR,boxR01LLR),(ruleR01LR,boxR01LR),(ruleR01RLR,boxR01RLR),(ruleR01RR,boxR01RR),(ruleR02L,boxR02L),(ruleR02R,boxR02R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((796,32,0,0),boxR00),((796,32,1,0),boxR01),((796,32,2,0),boxR02)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((796,32,0,0),boxR01LLL),((796,32,1,0),boxR01RLL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 796 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 796 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 796 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 796 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)
theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 4 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (796,32,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem exactR01LLL : native3View.lookup (796,32,0,0) = some boxR01LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(796,32,0,0),boxR01LLL,exactR01LLL,hit⟩
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem exactR01RLL : native3View.lookup (796,32,1,0) = some boxR01RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(796,32,1,0),boxR01RLL,exactR01RLL,hit⟩
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (796,32,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (796,32,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
end FifthStrict.CloudMiddle.Native3P0796B000
