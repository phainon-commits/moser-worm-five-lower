import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0780B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]
def boxR00L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def boxR00R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]
def boxR00RL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR00RR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-9518938776799475,-8159090380113836),(-4305441243766195,0)]
def boxR01L : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-9518938776799475,-8159090380113836),(-4305441243766195,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done
def boxR01R : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-9518938776799475,-8159090380113836),(-4305441243766195,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨54576013851192832,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨17481580186735104,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR02 : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-9518938776799475,-8159090380113836),(-4305441243766195,0)]
def boxR02L : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-9518938776799475,-8159090380113836),(-4305441243766195,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 5]⟩,.terminal⟩] .done
def boxR02R : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-9518938776799475,-8159090380113836),(-4305441243766195,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨54576013851192832,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨17481580186735104,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR03 : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]
def boxR03L : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 8, 4, 5]⟩,.terminal⟩] .done
def boxR04 : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR04L : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR04LL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR04LLL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def boxR04LLR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR04LR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR04LRL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def boxR04LRR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR04R : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def boxR05L : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 5]⟩,.terminal⟩] .done
def boxR05R : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 5, 12]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05R,boxR05R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((780,168,0,0),boxR00),((780,245,0,0),boxR01),((780,245,1,0),boxR02),((780,385,0,0),boxR03),((780,570,0,0),boxR04),((780,611,1,0),boxR05)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((780,570,0,0),boxR04LLL),((780,570,1,0),boxR04LLR),((780,570,2,0),boxR04LRL),((780,570,3,0),boxR04LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 780 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 780 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 780 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 780 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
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
theorem source_R00 : hybridView.lookup (780,168,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (780,245,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (780,245,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (780,385,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem exactR04LLL : native3View.lookup (780,570,0,0) = some boxR04LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(780,570,0,0),boxR04LLL,exactR04LLL,hit⟩
theorem exactR04LLR : native3View.lookup (780,570,1,0) = some boxR04LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(780,570,1,0),boxR04LLR,exactR04LLR,hit⟩
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem exactR04LRL : native3View.lookup (780,570,2,0) = some boxR04LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(780,570,2,0),boxR04LRL,exactR04LRL,hit⟩
theorem exactR04LRR : native3View.lookup (780,570,3,0) = some boxR04LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(780,570,3,0),boxR04LRR,exactR04LRR,hit⟩
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (780,570,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (780,611,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
end FifthStrict.CloudMiddle.Native3P0780B000
