import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0006B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-8245582911677411,-4305441243766195),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR00L : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-8245582911677411,-6275512077721803),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨44290964407238400,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨22046037849707776,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨5720591780981760,[2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6275512077721803,-4305441243766195),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR00RL : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6275512077721803,-5290476660743999),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨44290964407238400,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨22046037849707776,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨5720591780981760,[2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR00RR : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-5290476660743999,-4305441243766195),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR00RRL : Box := [(9432317002704587,14148475504056880),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-5290476660743999,-4305441243766195),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 7, 8, 4, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal (.cut 3 6 true (.side 9 true) .terminal .terminal))⟩] .done
def boxR00RRR : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-5290476660743999,-4305441243766195),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR01 : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR01L : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨44290964407238400,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨22046037849707776,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨5720591780981760,[2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR01RL : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-5381801554707744),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨44290964407238400,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨22046037849707776,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨5720591780981760,[2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR01RR : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-5381801554707744,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR01RRL : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨44290964407238400,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨22046037849707776,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨5720591780981760,[2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR01RRR : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR01RRRL : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def boxR01RRRLL : Box := [(9432317002704587,14148475504056880),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def ruleR01RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 7, 8, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01RRRLR : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def ruleR01RRRLR : FullHigh.Rule := .corner [⟨⟨46819571227718400,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨19249189763754752,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨5988833046454784,[2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR01RRRR : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def boxR01RRRRL : Box := [(9432317002704587,14148475504056880),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR01RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 8, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01RRRRR : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR01RRRRR : FullHigh.Rule := .corner [⟨⟨46819571227718400,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨19249189763754752,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨5988833046454784,[2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def boxR02L : Box := [(16506554754733027,17685594380071100),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def boxR02LL : Box := [(16506554754733027,17685594380071100),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 8, 9]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)
def boxR02LR : Box := [(16506554754733027,17685594380071100),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12]⟩,.terminal⟩] .done
def boxR02R : Box := [(17685594380071100,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RRL,boxR00RRL),(ruleR00RRR,boxR00RRR),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RRL,boxR01RRL),(ruleR01RRRLL,boxR01RRRLL),(ruleR01RRRLR,boxR01RRRLR),(ruleR01RRRRL,boxR01RRRRL),(ruleR01RRRRR,boxR01RRRRR),(ruleR02LL,boxR02LL),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((6,27,1,0),boxR00),((6,27,2,0),boxR01),((6,32,4,0),boxR02)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 6 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 6 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit
theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 0 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (6,27,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit
theorem geometryR01RRRLL : EfficientHigh.check ruleR01RRRLL boxR01RRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLL boxR01RRRLL).symm.trans geometryR01RRRLL) hit
theorem geometryR01RRRLR : EfficientHigh.check ruleR01RRRLR boxR01RRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLR boxR01RRRLR).symm.trans geometryR01RRRLR) hit
theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 0 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right
theorem geometryR01RRRRL : EfficientHigh.check ruleR01RRRRL boxR01RRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRL boxR01RRRRL).symm.trans geometryR01RRRRL) hit
theorem geometryR01RRRRR : EfficientHigh.check ruleR01RRRRR boxR01RRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR01RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRR boxR01RRRRR).symm.trans geometryR01RRRRR) hit
theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRR 0 hit with left | right
  · exact areaR01RRRRL p w left
  · exact areaR01RRRRR p w right
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 8 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (6,27,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (6,32,4,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
end FifthStrict.CloudMiddle.LateFirstP0006B000
