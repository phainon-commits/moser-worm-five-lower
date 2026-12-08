import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0227B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(219301370312881648,222838489188895868),(0,10878787173485113),(-2152720621883098,0),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(6458161865649291,8610882487532388)]
def boxR00L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(219301370312881648,222838489188895868),(0,10878787173485113),(-2152720621883098,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(6458161865649291,8610882487532388)]
def boxR00LL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(219301370312881648,222838489188895868),(0,10878787173485113),(-2152720621883098,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(6458161865649291,8610882487532388)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 6, 1, 9, 3, 4, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR00LR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(219301370312881648,222838489188895868),(0,10878787173485113),(-2152720621883098,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(6458161865649291,8610882487532388)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(219301370312881648,222838489188895868),(0,10878787173485113),(-2152720621883098,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(6458161865649291,8610882487532388)]
def boxR00RL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(219301370312881648,222838489188895868),(0,10878787173485113),(-2152720621883098,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(6458161865649291,8610882487532388)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 6, 1, 9, 3, 4, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR00RR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(219301370312881648,222838489188895868),(0,10878787173485113),(-2152720621883098,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(6458161865649291,8610882487532388)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 6, 1, 7, 10]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01 : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR01L : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR01LL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 2, 5, 1, 10]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR01LRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 5, 1, 7, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)
def boxR01LRR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR01R : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 5, 1, 7, 10]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)
def boxR02 : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR02L : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done
def boxR02R : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR02RL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 10]⟩,.terminal⟩] .done
def boxR02RR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR02RRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 10]⟩,.terminal⟩] .done
def boxR02RRR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 5, 3, 1, 6, 7, 10]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done
def boxR03 : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(0,4305441243766194)]
def boxR03L : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,4305441243766194)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 1, 3, 4, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(0,4305441243766194)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01LL,boxR01LL),(ruleR01LRL,boxR01LRL),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RRL,boxR02RRL),(ruleR02RRR,boxR02RRR),(ruleR03L,boxR03L),(ruleR03R,boxR03R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((227,187,0,0),boxR00),((227,241,0,0),boxR01),((227,241,1,0),boxR02),((227,377,0,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((227,241,0,0),boxR01LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 227 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 227 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 227 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 227 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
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
theorem source_R00 : hybridView.lookup (227,187,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)
theorem exactR01LRR : native3View.lookup (227,241,0,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(227,241,0,0),boxR01LRR,exactR01LRR,hit⟩
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (227,241,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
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
theorem source_R02 : hybridView.lookup (227,241,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (227,377,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0227B000
