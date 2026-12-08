import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0015B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def boxR00L : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def boxR00LL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,2690900777353871),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def boxR00LLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-17678029156913310),(2152720621883097,2690900777353871),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def boxR00LLLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,106113566280426603),(0,14148475504056880),(-19037877553598949,-17678029156913310),(2152720621883097,2690900777353871),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 4]⟩,.terminal⟩] .done
def boxR00LLLR : Box := [(56593902016227524,61310060517579817),(106113566280426603,113187804032455044),(0,14148475504056880),(-19037877553598949,-17678029156913310),(2152720621883097,2690900777353871),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 7, 4]⟩,.terminal⟩] .done
def boxR00LLR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-17678029156913310,-16318180760227671),(2152720621883097,2690900777353871),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨43925317428356096,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨28132276609571840,[2, 1, 3, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)
def boxR00LR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2690900777353871,3229080932824645),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨43925317428356096,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨28132276609571840,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(3229080932824645,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨43925317428356096,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨28132276609571840,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLLL,boxR00LLLL),(ruleR00LLLR,boxR00LLLR),(ruleR00LLR,boxR00LLR),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((15,7404,2,0),boxR00)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 15 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 15 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LLLL : EfficientHigh.check ruleR00LLLL boxR00LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLL boxR00LLLL).symm.trans geometryR00LLLL) hit
theorem geometryR00LLLR : EfficientHigh.check ruleR00LLLR boxR00LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLR boxR00LLLR).symm.trans geometryR00LLLR) hit
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLL 1 hit with left | right
  · exact areaR00LLLL p w left
  · exact areaR00LLLR p w right
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (15,7404,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
end FifthStrict.CloudMiddle.LateFirstP0015B006
