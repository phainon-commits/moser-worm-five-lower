import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0638B020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR00L : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨21055647009131264,[0, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨30975271552005888,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨909269390679808,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨10418379687007488,[0, 7, 8, 11, 5]⟩,.terminal⟩,⟨⟨8699026399103488,[0, 7, 10, 8, 5]⟩,.terminal⟩] (.branch (2,0) (.branch (1,3) .done .done) .done)
def boxR00R : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR00RL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨21055647009131264,[0, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨30975271552005888,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨909269390679808,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨10418379687007488,[0, 7, 8, 11, 5]⟩,.terminal⟩,⟨⟨8699026399103488,[0, 7, 10, 8, 5]⟩,.terminal⟩] .done
def boxR00RR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 11, 5]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (0,3) (.branch (1,0) (.branch (2,3) .done .done) (.branch (0,0) .done (.branch (1,3) (.branch (2,1) .done .done) .done))) .done) .done) .done))
def boxR01 : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR01L : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨21055647009131264,[0, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨30975271552005888,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨909269390679808,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨10418379687007488,[0, 7, 8, 11, 5]⟩,.terminal⟩,⟨⟨8699026399103488,[0, 7, 10, 8, 5]⟩,.terminal⟩] (.branch (2,0) (.branch (1,3) .done .done) .done)
def boxR01R : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR01RL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨21055647009131264,[0, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨30975271552005888,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨909269390679808,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨10418379687007488,[0, 7, 8, 11, 5]⟩,.terminal⟩,⟨⟨8699026399103488,[0, 7, 10, 8, 5]⟩,.terminal⟩] .done
def boxR01RR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR01RRL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 5]⟩,.terminal⟩] .done
def boxR01RRR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR02 : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR02L : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨21055647009131264,[0, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨30975271552005888,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨909269390679808,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨10418379687007488,[0, 7, 8, 11, 5]⟩,.terminal⟩,⟨⟨8699026399103488,[0, 7, 10, 8, 5]⟩,.terminal⟩] (.branch (2,0) (.branch (1,3) .done .done) .done)
def boxR02R : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR02RL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR02RLL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨21055647009131264,[0, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨30975271552005888,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨909269390679808,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨10418379687007488,[0, 7, 8, 11, 5]⟩,.terminal⟩,⟨⟨8699026399103488,[0, 7, 10, 8, 5]⟩,.terminal⟩] .done
def boxR02RLR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR02RR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR03L : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨21055647009131264,[0, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨30975271552005888,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨909269390679808,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨10418379687007488,[0, 7, 8, 11, 5]⟩,.terminal⟩,⟨⟨8699026399103488,[0, 7, 10, 8, 5]⟩,.terminal⟩] (.branch (2,0) (.branch (1,3) .done .done) .done)
def boxR03R : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR03RL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR03RLL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨21055647009131264,[0, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨30975271552005888,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨909269390679808,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨10418379687007488,[0, 7, 8, 11, 5]⟩,.terminal⟩,⟨⟨8699026399103488,[0, 7, 10, 8, 5]⟩,.terminal⟩] .done
def boxR03RLR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR03RR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def boxR03RRL : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨21055647009131264,[0, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨30975271552005888,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨909269390679808,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨10418379687007488,[0, 7, 8, 11, 5]⟩,.terminal⟩,⟨⟨8699026399103488,[0, 7, 10, 8, 5]⟩,.terminal⟩] .done
def boxR03RRR : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RRL,boxR01RRL),(ruleR02L,boxR02L),(ruleR02RLL,boxR02RLL),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03RLL,boxR03RLL),(ruleR03RRL,boxR03RRL)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((638,3609,2,0),boxR00),((638,3609,3,0),boxR01),((638,3609,4,0),boxR02),((638,3609,5,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((638,3609,0,0),boxR01RRR),((638,3609,1,0),boxR02RLR),((638,3609,2,0),boxR03RLR),((638,3609,3,0),boxR03RRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 638 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 638 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 638 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 638 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
theorem source_R00 : hybridView.lookup (638,3609,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)
theorem exactR01RRR : native3View.lookup (638,3609,0,0) = some boxR01RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3609,0,0),boxR01RRR,exactR01RRR,hit⟩
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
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
theorem source_R01 : hybridView.lookup (638,3609,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)
theorem exactR02RLR : native3View.lookup (638,3609,1,0) = some boxR02RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3609,1,0),boxR02RLR,exactR02RLR,hit⟩
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (638,3609,4,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)
theorem exactR03RLR : native3View.lookup (638,3609,2,0) = some boxR03RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3609,2,0),boxR03RLR,exactR03RLR,hit⟩
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)
theorem exactR03RRR : native3View.lookup (638,3609,3,0) = some boxR03RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3609,3,0),boxR03RRR,exactR03RRR,hit⟩
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (638,3609,5,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0638B020
