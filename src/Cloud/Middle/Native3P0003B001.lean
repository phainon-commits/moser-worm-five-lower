import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0003B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(81353734148327062,84890853024341283),(0,14148475504056880),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,4305441243766194)]
def boxR00L : Box := [(56593902016227524,66026219018932111),(81353734148327062,84890853024341283),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,4305441243766194)]
def boxR00LL : Box := [(56593902016227524,66026219018932111),(81353734148327062,84890853024341283),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨27624449748122624,[2, 1, 7, 0]⟩,.terminal⟩,⟨⟨9154369856494336,[2, 1, 7, 4, 0]⟩,.terminal⟩,⟨⟨35278774433308672,[2, 5, 1, 7, 0]⟩,.terminal⟩,⟨⟨2304,[2, 1, 7, 12, 0]⟩,.terminal⟩] .done
def boxR00LR : Box := [(56593902016227524,66026219018932111),(81353734148327062,84890853024341283),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,4305441243766194)]
def boxR00LRL : Box := [(56593902016227524,66026219018932111),(81353734148327062,84890853024341283),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR00LRR : Box := [(56593902016227524,66026219018932111),(81353734148327062,84890853024341283),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-2719696793371279,0),(0,4305441243766194)]
def boxR00R : Box := [(56593902016227524,66026219018932111),(81353734148327062,84890853024341283),(7074237752028440,14148475504056880),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00R,boxR00R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((3,202,0,0),boxR00)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((3,202,0,0),boxR00LRL),((3,202,1,0),boxR00LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 3 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 3 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 3 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 3 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem exactR00LRL : native3View.lookup (3,202,0,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(3,202,0,0),boxR00LRL,exactR00LRL,hit⟩
theorem exactR00LRR : native3View.lookup (3,202,1,0) = some boxR00LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(3,202,1,0),boxR00LRR,exactR00LRR,hit⟩
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (3,202,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
end FifthStrict.CloudMiddle.Native3P0003B001
