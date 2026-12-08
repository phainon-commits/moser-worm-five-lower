import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0675B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR00LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 3, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,8610882487532388)]
def boxR01L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,8610882487532388)]
def boxR01LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 10, 11]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 10, 11]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 10]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02LLL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def boxR02LLR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 9, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 3 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done
def boxR02LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 3, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02RL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 10]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02RR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 3, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,8610882487532388)]
def boxR03L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,8610882487532388)]
def boxR03LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,8610882487532388)]
def boxR03LLL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,4305441243766194)]
def boxR03LLR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 10, 11]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR03LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 10, 11]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)
def boxR03R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,8610882487532388)]
def boxR03RL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 10, 11]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 10, 11]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01LL,boxR01LL),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02LLR,boxR02LLR),(ruleR02LR,boxR02LR),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR),(ruleR03LLR,boxR03LLR),(ruleR03LR,boxR03LR),(ruleR03RL,boxR03RL),(ruleR03RR,boxR03RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((675,189,0,0),boxR00),((675,189,1,0),boxR01),((675,189,2,0),boxR02),((675,189,3,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((675,189,0,0),boxR02LLL),((675,189,1,0),boxR03LLL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 675 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 675 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 675 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 675 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (675,189,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (675,189,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem exactR02LLL : native3View.lookup (675,189,0,0) = some boxR02LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(675,189,0,0),boxR02LLL,exactR02LLL,hit⟩
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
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
theorem source_R02 : hybridView.lookup (675,189,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem exactR03LLL : native3View.lookup (675,189,1,0) = some boxR03LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(675,189,1,0),boxR03LLL,exactR03LLL,hit⟩
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)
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
theorem source_R03 : hybridView.lookup (675,189,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0675B000
