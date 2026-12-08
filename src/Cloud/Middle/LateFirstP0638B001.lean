import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0638B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(8842797190035550,10611356628042660),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12279212102093436),(0,2719696793371278),(0,2152720621883097)]
def boxR00L : Box := [(14148475504056880,14737995316725916),(254672559073023850,261746796825052290),(8842797190035550,10611356628042660),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12279212102093436),(0,2719696793371278),(0,2152720621883097)]
def boxR00LL : Box := [(14148475504056880,14737995316725916),(254672559073023850,261746796825052290),(8842797190035550,9727076909039105),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12279212102093436),(0,2719696793371278),(0,2152720621883097)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨36028797018963968,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨36028797018963968,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done
def boxR00LR : Box := [(14148475504056880,14737995316725916),(254672559073023850,261746796825052290),(9727076909039105,10611356628042660),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12279212102093436),(0,2719696793371278),(0,2152720621883097)]
def boxR00LRL : Box := [(14148475504056880,14737995316725916),(254672559073023850,261746796825052290),(9727076909039105,10611356628042660),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,12279212102093436),(0,2719696793371278),(0,2152720621883097)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5, 6]⟩,.terminal⟩] .done
def boxR00LRR : Box := [(14148475504056880,14737995316725916),(254672559073023850,261746796825052290),(9727076909039105,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(8610882487532388,12279212102093436),(0,2719696793371278),(0,2152720621883097)]
def boxR00LRRL : Box := [(14148475504056880,14737995316725916),(254672559073023850,261746796825052290),(9727076909039105,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(8610882487532388,10445047294812912),(0,2719696793371278),(0,2152720621883097)]
def ruleR00LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR00LRRR : Box := [(14148475504056880,14737995316725916),(254672559073023850,261746796825052290),(9727076909039105,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(10445047294812912,12279212102093436),(0,2719696793371278),(0,2152720621883097)]
def ruleR00LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5, 6]⟩,.terminal⟩] .done
def boxR00R : Box := [(14737995316725916,15327515129394953),(254672559073023850,261746796825052290),(8842797190035550,10611356628042660),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12279212102093436),(0,2719696793371278),(0,2152720621883097)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨36028797018963968,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨36028797018963968,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8368746633710799),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 8, 5, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) (.branch (1,1) (.branch (0,0) .done .done) .done) .done))
def boxR02 : Box := [(15327515129394953,16506554754733027),(261746796825052290,263515356263059400),(3537118876014220,7074237752028440),(14059230671486038,14958332363542030),(6189071787913903,6458161865649291),(5439393586742556,6356178032231472),(8610882487532388,8879972565267775),(322190399645846,2350177164521470),(1492972099510934,2152720621883097)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03L : Box := [(9432317002704587,11790396253380733),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03LL : Box := [(9432317002704587,11790396253380733),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03LLL : Box := [(9432317002704587,10611356628042660),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR03LLR : Box := [(10611356628042660,11790396253380733),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨28318871091902976,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26753765981533696,[1, 3, 5, 4, 0, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2879571755728640,[5, 0, 2, 7, 1, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14105385208762624,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done
def boxR03LR : Box := [(9432317002704587,11790396253380733),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨28318871091902976,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26753765981533696,[1, 3, 5, 4, 0, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2879571755728640,[5, 0, 2, 7, 1, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14105385208762624,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done
def boxR03R : Box := [(11790396253380733,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨28318871091902976,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26753765981533696,[1, 3, 5, 4, 0, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2879571755728640,[5, 0, 2, 7, 1, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14105385208762624,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LRL,boxR00LRL),(ruleR00LRRL,boxR00LRRL),(ruleR00LRRR,boxR00LRRR),(ruleR00R,boxR00R),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03LLL,boxR03LLL),(ruleR03LLR,boxR03LLR),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((638,2973,0,0),boxR00),((638,3330,12,0),boxR01),((638,3482,0,0),boxR02),((638,3535,3,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 638 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 638 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit
theorem geometryR00LRRL : EfficientHigh.check ruleR00LRRL boxR00LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRL boxR00LRRL).symm.trans geometryR00LRRL) hit
theorem geometryR00LRRR : EfficientHigh.check ruleR00LRRR boxR00LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRR boxR00LRRR).symm.trans geometryR00LRRR) hit
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRR 6 hit with left | right
  · exact areaR00LRRL p w left
  · exact areaR00LRRR p w right
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (638,2973,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (638,3330,12,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (638,3482,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (638,3535,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
end FifthStrict.CloudMiddle.LateFirstP0638B001
