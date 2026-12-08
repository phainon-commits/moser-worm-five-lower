import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0647B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR00L : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR00LL : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-32636361520455340),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00LLL : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-32636361520455340),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR00LLR : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-32636361520455340),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 3, 1, 5]⟩,.terminal⟩] (.branch (1,1) .done .done)
def boxR00LR : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-32636361520455340),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 12, 1, 8, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR00RL : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00RLL : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR00RLR : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00RR : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 8, 5, 6]⟩,.terminal⟩] .done
def boxR01 : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR01L : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR01LL : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01LLL : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10, 11]⟩,.terminal⟩] .done
def boxR01LLR : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01LR : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 5, 6, 11]⟩,.terminal⟩] .done
def boxR01R : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR01RL : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01RLL : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 5, 10, 11]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR01RLR : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 1, 5, 4, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR01RR : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 5, 4, 11]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR02L : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR02LL : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR02LLL : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR02LLR : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR02LR : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 8, 5]⟩,.terminal⟩] .done
def boxR02R : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR02RL : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR02RLL : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10, 11]⟩,.terminal⟩] .done
def boxR02RLR : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR02RR : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 8, 5, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]
def boxR03L : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR03LL : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done) .done)
def boxR03LR : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR03LRL : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR03LRR : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨16926238265115392,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨55131355772812544,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done
def boxR03R : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 3, 1, 5, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) .done (.branch (1,1) (.branch (0,1) .done .done) .done)) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LLR,boxR00LLR),(ruleR00LR,boxR00LR),(ruleR00RLL,boxR00RLL),(ruleR00RR,boxR00RR),(ruleR01LLL,boxR01LLL),(ruleR01LR,boxR01LR),(ruleR01RLL,boxR01RLL),(ruleR01RLR,boxR01RLR),(ruleR01RR,boxR01RR),(ruleR02LR,boxR02LR),(ruleR02RLL,boxR02RLL),(ruleR02RR,boxR02RR),(ruleR03LL,boxR03LL),(ruleR03LRR,boxR03LRR),(ruleR03R,boxR03R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((647,507,1,0),boxR00),((647,507,2,0),boxR01),((647,507,3,0),boxR02),((647,557,0,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((647,507,0,0),boxR00RLR),((647,507,1,0),boxR01LLR),((647,507,2,0),boxR02LLL),((647,507,3,0),boxR02LLR),((647,507,4,0),boxR02RLR),((647,557,0,0),boxR03LRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 647 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 647 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 647 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 647 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)
theorem exactR00RLR : native3View.lookup (647,507,0,0) = some boxR00RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(647,507,0,0),boxR00RLR,exactR00RLR,hit⟩
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (647,507,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem exactR01LLR : native3View.lookup (647,507,1,0) = some boxR01LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(647,507,1,0),boxR01LLR,exactR01LLR,hit⟩
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (647,507,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem exactR02LLL : native3View.lookup (647,507,2,0) = some boxR02LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(647,507,2,0),boxR02LLL,exactR02LLL,hit⟩
theorem exactR02LLR : native3View.lookup (647,507,3,0) = some boxR02LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(647,507,3,0),boxR02LLR,exactR02LLR,hit⟩
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)
theorem exactR02RLR : native3View.lookup (647,507,4,0) = some boxR02RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(647,507,4,0),boxR02RLR,exactR02RLR,hit⟩
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (647,507,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem exactR03LRL : native3View.lookup (647,557,0,0) = some boxR03LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(647,557,0,0),boxR03LRL,exactR03LRL,hit⟩
theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (647,557,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0647B000
