import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0239B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(56593902016227522,113187804032455044),(169781706048682566,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,34443529950129554),(-10878787173485114,0),(0,17221764975064777)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(56593902016227522,113187804032455044),(169781706048682566,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def boxR00LL : Box := [(56593902016227524,75458536021636699),(56593902016227522,84890853024341283),(169781706048682566,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def boxR00LLL : Box := [(56593902016227524,75458536021636699),(56593902016227522,84890853024341283),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def boxR00LLR : Box := [(56593902016227524,75458536021636699),(56593902016227522,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 3, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done .done))
def boxR00LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(169781706048682566,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def boxR00LRL : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def boxR00LRR : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 3, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done .done))
def boxR00R : Box := [(56593902016227524,75458536021636699),(56593902016227522,113187804032455044),(169781706048682566,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(17221764975064777,34443529950129554),(-10878787173485114,0),(0,17221764975064777)]
def boxR00RL : Box := [(56593902016227524,75458536021636699),(56593902016227522,84890853024341283),(169781706048682566,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(17221764975064777,34443529950129554),(-10878787173485114,0),(0,17221764975064777)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 7, 10]⟩,.terminal⟩] .done
def boxR00RR : Box := [(56593902016227524,75458536021636699),(84890853024341283,113187804032455044),(169781706048682566,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(17221764975064777,34443529950129554),(-10878787173485114,0),(0,17221764975064777)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 7]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLR,boxR00LLR),(ruleR00LRR,boxR00LRR),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((239,262,0,0),boxR00)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((239,262,0,0),boxR00LLL),((239,262,1,0),boxR00LRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 239 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 239 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 239 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 239 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem exactR00LLL : native3View.lookup (239,262,0,0) = some boxR00LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(239,262,0,0),boxR00LLL,exactR00LLL,hit⟩
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem exactR00LRL : native3View.lookup (239,262,1,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(239,262,1,0),boxR00LRL,exactR00LRL,hit⟩
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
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
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (239,262,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
end FifthStrict.CloudMiddle.Native3P0239B000
