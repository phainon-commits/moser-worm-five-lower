import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0159B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(0,5439393586742556),(0,8610882487532388)]
def boxR00L : Box := [(9432317002704587,18864634005409174),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 7]⟩,(.rotate 3 .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))
def boxR00R : Box := [(9432317002704587,18864634005409174),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))
def boxR01 : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def boxR01L : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def boxR01LL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def boxR01LLL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨5825325893390848,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨18347559305019136,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨5134866943142912,[0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23930425169557248,[2, 1, 3, 7, 4, 0]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18819416726817792,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01LLR : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 7, 10, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨5825325893390848,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨18347559305019136,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨5134866943142912,[0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23930425169557248,[2, 1, 3, 7, 4, 0]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18819416726817792,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def boxR01RL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def boxR01RLL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨5825325893390848,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨18347559305019136,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨5134866943142912,[0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23930425169557248,[2, 1, 3, 7, 4, 0]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18819416726817792,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RLR : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def boxR01RR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨5825325893390848,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨18347559305019136,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨5134866943142912,[0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23930425169557248,[2, 1, 3, 7, 4, 0]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18819416726817792,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01LLL,boxR01LLL),(ruleR01LLR,boxR01LLR),(ruleR01LR,boxR01LR),(ruleR01RLL,boxR01RLL),(ruleR01RR,boxR01RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((159,1276,3,0),boxR00),((159,1481,0,0),boxR01)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((159,1481,0,0),boxR01RLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 159 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 159 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 159 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 159 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (159,1276,3,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem exactR01RLR : native3View.lookup (159,1481,0,0) = some boxR01RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(159,1481,0,0),boxR01RLR,exactR01RLR,hit⟩
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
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
theorem source_R01 : hybridView.lookup (159,1481,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
end FifthStrict.CloudMiddle.Native3P0159B003
