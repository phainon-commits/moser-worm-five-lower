import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0667B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(0,5439393586742556),(0,8610882487532388)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(0,5439393586742556),(0,8610882487532388)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 9, 3, 5, 4]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR00R : Box := [(56593902016227524,75458536021636699),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(0,5439393586742556),(0,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 9, 3, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done
def boxR01 : Box := [(56593902016227524,75458536021636699),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(0,5439393586742556),(0,8610882487532388)]
def boxR01L : Box := [(56593902016227524,75458536021636699),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(0,5439393586742556),(0,8610882487532388)]
def boxR01LL : Box := [(56593902016227524,75458536021636699),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(0,5439393586742556),(0,4305441243766194)]
def boxR01LLL : Box := [(56593902016227524,66026219018932111),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(0,5439393586742556),(0,4305441243766194)]
def boxR01LLR : Box := [(66026219018932111,75458536021636699),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(0,5439393586742556),(0,4305441243766194)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(56593902016227524,75458536021636699),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR01LRL : Box := [(56593902016227524,66026219018932111),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(0,5439393586742556),(4305441243766194,8610882487532388)]
def boxR01LRR : Box := [(66026219018932111,75458536021636699),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 3, 10, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR01R : Box := [(56593902016227524,75458536021636699),(314803579965265592,318340698841279812),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(0,5439393586742556),(0,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 9, 3, 4]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01LLR,boxR01LLR),(ruleR01LRR,boxR01LRR),(ruleR01R,boxR01R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((667,288,0,0),boxR00),((667,288,1,0),boxR01)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((667,288,0,0),boxR01LLL),((667,288,1,0),boxR01LRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 667 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 667 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 667 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 667 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (667,288,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem exactR01LLL : native3View.lookup (667,288,0,0) = some boxR01LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(667,288,0,0),boxR01LLL,exactR01LLL,hit⟩
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem exactR01LRL : native3View.lookup (667,288,1,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(667,288,1,0),boxR01LRL,exactR01LRL,hit⟩
theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 0 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (667,288,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
end FifthStrict.CloudMiddle.Native3P0667B000
