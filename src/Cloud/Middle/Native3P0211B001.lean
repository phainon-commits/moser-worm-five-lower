import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0211B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 12, 9, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR00RL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR00RLL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR00RLR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 12, 9, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)
def boxR00RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done))) .done)
def boxR01 : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR01L : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 12, 9, 3, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR01RL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 12, 9, 3, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,3) .done .done))
def boxR01RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 3, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)
def boxR02 : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 9, 10]⟩,.terminal⟩] (.branch (1,1) .done .done)
def boxR02R : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR02RL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR02RLL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 7, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)
def boxR02RLR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR02RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR02RRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR02RRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR03 : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR03L : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 12, 9, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done))
def boxR03R : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 3, 7, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RLR,boxR00RLR),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR),(ruleR02L,boxR02L),(ruleR02RLL,boxR02RLL),(ruleR03L,boxR03L),(ruleR03R,boxR03R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((211,268,0,0),boxR00),((211,268,1,0),boxR01),((211,268,2,0),boxR02),((211,268,3,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((211,268,0,0),boxR00RLL),((211,268,1,0),boxR02RLR),((211,268,2,0),boxR02RRL),((211,268,3,0),boxR02RRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 211 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 211 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 211 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 211 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem exactR00RLL : native3View.lookup (211,268,0,0) = some boxR00RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(211,268,0,0),boxR00RLL,exactR00RLL,hit⟩
theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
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
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (211,268,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (211,268,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)
theorem exactR02RLR : native3View.lookup (211,268,1,0) = some boxR02RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(211,268,1,0),boxR02RLR,exactR02RLR,hit⟩
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem exactR02RRL : native3View.lookup (211,268,2,0) = some boxR02RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(211,268,2,0),boxR02RRL,exactR02RRL,hit⟩
theorem exactR02RRR : native3View.lookup (211,268,3,0) = some boxR02RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(211,268,3,0),boxR02RRR,exactR02RRR,hit⟩
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (211,268,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (211,268,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0211B001
