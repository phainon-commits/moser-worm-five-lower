import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0653B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def boxR00L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 5, 10]⟩,(.rotate 3 .terminal)⟩] .done
def boxR00R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 4, 5, 10]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,0),(-4305441243766195,0)]
def boxR01L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 5]⟩,.terminal⟩] .done
def boxR01R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(-4305441243766195,0)]
def boxR02L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 5]⟩,.terminal⟩] .done
def boxR02R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR03L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR03LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 8, 5]⟩,.terminal⟩] .done
def boxR03LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def boxR03LRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def boxR03LRR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 8, 5]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def boxR04L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def boxR04LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR04LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def boxR04LRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]
def boxR04LRR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5]⟩,.terminal⟩] .done
def boxR04R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03LL,boxR03LL),(ruleR03LRR,boxR03LRR),(ruleR03R,boxR03R),(ruleR04LL,boxR04LL),(ruleR04LRR,boxR04LRR),(ruleR04R,boxR04R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((653,128,0,0),boxR00),((653,128,1,0),boxR01),((653,128,2,0),boxR02),((653,354,0,0),boxR03),((653,354,1,0),boxR04)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((653,354,0,0),boxR03LRL),((653,354,1,0),boxR04LRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 653 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 653 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 653 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 653 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
theorem source_R00 : hybridView.lookup (653,128,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (653,128,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (653,128,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem exactR03LRL : native3View.lookup (653,354,0,0) = some boxR03LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(653,354,0,0),boxR03LRL,exactR03LRL,hit⟩
theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (653,354,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)
theorem exactR04LRL : native3View.lookup (653,354,1,0) = some boxR04LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(653,354,1,0),boxR04LRL,exactR04LRL,hit⟩
theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (653,354,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
end FifthStrict.CloudMiddle.Native3P0653B000
