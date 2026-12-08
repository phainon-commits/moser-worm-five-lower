import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0410B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(141484755040568805,169781706048682566),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(0,8610882487532388)]
def boxR00L : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(0,8610882487532388)]
def boxR00LL : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,5439393586742556),(0,8610882487532388)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨12079801876178688,[4, 8, 1, 6]⟩,.terminal⟩,⟨⟨786702418649856,[4, 2, 1, 6]⟩,.terminal⟩,⟨⟨33185251345540096,[4, 0, 8, 1, 6]⟩,.terminal⟩,⟨⟨26005838397559296,[4, 0, 8, 2, 1]⟩,.terminal⟩] .done
def boxR00LR : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(0,8610882487532388)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 8, 1, 6]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(0,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨12079801876178688,[4, 8, 1, 6]⟩,.terminal⟩,⟨⟨786702418649856,[4, 2, 1, 6]⟩,.terminal⟩,⟨⟨33185251345540096,[4, 0, 8, 1, 6]⟩,.terminal⟩,⟨⟨26005838397559296,[4, 0, 8, 2, 1]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((410,320,0,0),boxR00)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart hybridView 410 batchLook_hybridView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 410 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp batchAll).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (410,320,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
end FifthStrict.CloudMiddle.Native3P0410B000
