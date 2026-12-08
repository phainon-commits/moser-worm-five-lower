import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0023B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-21757574346970227),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777)]
def boxR00L : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-32636361520455340),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 3, 1, 7]⟩,.terminal⟩] .done
def boxR00R : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777)]
def boxR00RL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]
def boxR00RLL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]
def boxR00RLR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]
def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 3, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR00RR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 3, 10, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)
def boxR01 : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,0),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777)]
def boxR01L : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777)]
def boxR01LL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]
def boxR01LLL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]
def boxR01LLR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 7, 0]⟩,.terminal⟩] .done
def boxR01LR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 10, 11, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)
def boxR01R : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 10, 11, 7, 4, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 2 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done) .done)
def boxR02 : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,56593902016227522),(-21757574346970227,0),(-4305441243766195,0),(-21757574346970227,0),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-21757574346970227,0),(-4305441243766195,0),(-21757574346970227,0),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]
def boxR02LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,0),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]
def boxR02LLL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]
def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 7, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def boxR02LLR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-10878787173485114,0),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 4]⟩,.terminal⟩] .done
def boxR02LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-4305441243766195,0),(-21757574346970227,0),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]
def boxR02LRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]
def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done)) (.branch (2,1) .done .done))) .done)
def boxR02LRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]
def boxR02R : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-21757574346970227,0),(-4305441243766195,0),(-21757574346970227,0),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RLR,boxR00RLR),(ruleR00RR,boxR00RR),(ruleR01LLR,boxR01LLR),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02LLL,boxR02LLL),(ruleR02LLR,boxR02LLR),(ruleR02LRL,boxR02LRL),(ruleR02R,boxR02R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((23,36,0,0),boxR00),((23,36,1,0),boxR01),((23,117,0,0),boxR02)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((23,36,0,0),boxR00RLL),((23,36,1,0),boxR01LLL),((23,117,0,0),boxR02LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 23 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 23 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 23 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 23 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem exactR00RLL : native3View.lookup (23,36,0,0) = some boxR00RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(23,36,0,0),boxR00RLL,exactR00RLL,hit⟩
theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (23,36,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem exactR01LLL : native3View.lookup (23,36,1,0) = some boxR01LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(23,36,1,0),boxR01LLL,exactR01LLL,hit⟩
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (23,36,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)
theorem exactR02LRR : native3View.lookup (23,117,0,0) = some boxR02LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(23,117,0,0),boxR02LRR,exactR02LRR,hit⟩
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (23,117,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
end FifthStrict.CloudMiddle.Native3P0023B000
