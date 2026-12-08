import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0606B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(265283915701066510,268821034577080730),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def boxR00L : Box := [(0,9432317002704587),(265283915701066510,268821034577080730),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(-1359848396685640,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def boxR00LL : Box := [(0,9432317002704587),(265283915701066510,268821034577080730),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,4843621399236968),(-1359848396685640,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 5]⟩,.terminal⟩] .done
def boxR00LR : Box := [(0,9432317002704587),(265283915701066510,268821034577080730),(0,7074237752028440),(8159090380113834,10878787173485113),(4843621399236968,5381801554707742),(-1359848396685640,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨56225791668428544,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨15831802369499392,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(0,9432317002704587),(265283915701066510,268821034577080730),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(-1359848396685640,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨56225791668428544,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨15831802369499392,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,679924198342819),(0,2152720621883097)]
def boxR01L : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,679924198342819),(0,2152720621883097)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨21394864428559104,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨26767501065606144,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨816087607142656,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23079140936620032,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,679924198342819),(0,2152720621883097)]
def boxR01RL : Box := [(14148475504056880,14737995316725916),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,679924198342819),(0,2152720621883097)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩] .done
def boxR01RR : Box := [(14737995316725916,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,679924198342819),(0,2152720621883097)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨21394864428559104,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨26767501065606144,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨816087607142656,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23079140936620032,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def boxR02L : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def boxR02LL : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done
def boxR02LR : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 6]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done))
def boxR02R : Box := [(17685594380071100,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR),(ruleR02LL,boxR02LL),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((606,86,1,0),boxR00),((606,118,0,0),boxR01),((606,123,10,0),boxR02)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 606 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 606 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (606,86,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (606,118,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (606,123,10,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
end FifthStrict.CloudMiddle.LateFirstP0606B000
