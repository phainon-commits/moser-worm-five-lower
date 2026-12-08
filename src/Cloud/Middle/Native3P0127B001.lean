import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0127B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(8159090380113834,9518938776799473),(0,4305441243766194)]
def boxR00L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(8159090380113834,9518938776799473),(0,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(8159090380113834,9518938776799473),(0,4305441243766194)]
def boxR00RL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(8159090380113834,9518938776799473),(0,4305441243766194)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 6, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR00RR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(8159090380113834,9518938776799473),(0,4305441243766194)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,9432317002704587),(84890853024341283,113187804032455044),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,10878787173485113),(0,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def boxR01L : Box := [(0,9432317002704587),(84890853024341283,113187804032455044),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def boxR01LL : Box := [(0,9432317002704587),(84890853024341283,99039328528398163),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done
def boxR01LR : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def boxR01LRL : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def boxR01LRR : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def boxR01R : Box := [(0,9432317002704587),(84890853024341283,113187804032455044),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR02 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]
def boxR02L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]
def boxR02RL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done
def boxR02RR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 7]⟩,.terminal⟩] .done
def boxR03 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]
def boxR03L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]
def boxR03RL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01LL,boxR01LL),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03RL,boxR03RL),(ruleR03RR,boxR03RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((127,1001,0,0),boxR00),((127,1083,0,0),boxR01),((127,1481,0,0),boxR02),((127,1481,1,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((127,1083,0,0),boxR01LRL),((127,1083,1,0),boxR01LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 127 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 127 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 127 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 127 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (127,1001,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem exactR01LRL : native3View.lookup (127,1083,0,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(127,1083,0,0),boxR01LRL,exactR01LRL,hit⟩
theorem exactR01LRR : native3View.lookup (127,1083,1,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(127,1083,1,0),boxR01LRR,exactR01LRR,hit⟩
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (127,1083,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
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
theorem source_R02 : hybridView.lookup (127,1481,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (127,1481,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0127B001
