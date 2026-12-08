import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0906B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR00L : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,538180155470774),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR00LL : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,538180155470774),(-16318180760227671,-14958332363542032),(-538180155470775,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR00LLL : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,538180155470774),(-16318180760227671,-14958332363542032),(-538180155470775,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨31423940941164800,[0, 6, 7, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨21935867897407744,[0, 6, 1, 4]⟩,.terminal⟩] .done
def boxR00LLR : Box := [(9432317002704587,18864634005409174),(360786125353450453,367860363105478894),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,538180155470774),(-16318180760227671,-14958332363542032),(-538180155470775,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 4]⟩,.terminal⟩] .done
def boxR00LR : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,538180155470774),(-14958332363542032,-13598483966856393),(-538180155470775,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨31423940941164800,[0, 6, 7, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨21935867897407744,[0, 6, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨31423940941164800,[0, 6, 7, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨21935867897407744,[0, 6, 1, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-5394397942721513,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR01L : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(-5394397942721513,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR01LL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-19037877553598949,-17678029156913310),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(-5394397942721513,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done
def boxR01LR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-17678029156913310,-16318180760227671),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(-5394397942721513,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨43638911217638144,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨28418682820289792,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(3229080932824645,4305441243766194),(-16318180760227671,-10878787173485114),(-5394397942721513,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨43638911217638144,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨28418682820289792,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-5480212772613163,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR02L : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(-5480212772613163,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR02LL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-19037877553598949,-17678029156913310),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(-5480212772613163,0),(-5439393586742557,0),(0,8610882487532388)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR02LR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-17678029156913310,-16318180760227671),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(-5480212772613163,0),(-5439393586742557,0),(0,8610882487532388)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨43638911217638144,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨28418682820289792,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(3229080932824645,4305441243766194),(-16318180760227671,-10878787173485114),(-5480212772613163,0),(-5439393586742557,0),(0,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨43638911217638144,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨28418682820289792,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-6809297800820174,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR03L : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,3229080932824645),(-21757574346970227,-16318180760227671),(-6809297800820174,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) .done .done))
def boxR03R : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(-6809297800820174,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨43638911217638144,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨28418682820289792,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-6840199700023340,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done
def boxR05 : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-7558566354569416,0),(-5439393586742557,0),(0,8610882487532388)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 8, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LLR,boxR00LLR),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01LL,boxR01LL),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04,boxR04),(ruleR05,boxR05)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((906,59,0,0),boxR00),((906,136,2,0),boxR01),((906,136,4,0),boxR02),((906,136,5,0),boxR03),((906,136,6,0),boxR04),((906,136,8,0),boxR05)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 906 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 906 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (906,59,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (906,136,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (906,136,4,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (906,136,5,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (906,136,6,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (906,136,8,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
end FifthStrict.CloudMiddle.LateFirstP0906B000
