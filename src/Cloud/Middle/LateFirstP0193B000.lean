import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0193B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-8584042474905141,-4305441243766195),(-5439393586742557,0),(-6996342021120067,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,1) (.branch (1,0) (.branch (2,1) .done .done) .done) .done)) .done)))
def boxR01 : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,15966908636204056),(-8250754485201513,-4305441243766195),(-5089447322449241,0),(-6996342021120067,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]
def boxR01L : Box := [(56593902016227524,66026219018932111),(81353734148327062,82238013867330617),(219301370312881648,226375608064910089),(10878787173485113,15966908636204056),(-8250754485201513,-4305441243766195),(-5089447322449241,0),(-6996342021120067,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,15966908636204056),(-8250754485201513,-4305441243766195),(-5089447322449241,0),(-6996342021120067,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]
def boxR01RL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,15966908636204056),(-8250754485201513,-4305441243766195),(-5089447322449241,0),(-6996342021120067,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 1, 7, 10]⟩,.terminal⟩] .done
def boxR01RR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,15966908636204056),(-8250754485201513,-4305441243766195),(-5089447322449241,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01RRL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,15966908636204056),(-8250754485201513,-4305441243766195),(-5089447322449241,-2544723661224621),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 7]⟩,.terminal⟩] .done
def boxR01RRR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,15966908636204056),(-8250754485201513,-4305441243766195),(-2544723661224621,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01RRRL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13422847904844584),(-8250754485201513,-4305441243766195),(-2544723661224621,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01RRRLL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13422847904844584),(-8250754485201513,-4305441243766195),(-2544723661224621,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def boxR01RRRLLL : Box := [(56593902016227524,61310060517579817),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13422847904844584),(-8250754485201513,-4305441243766195),(-2544723661224621,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def boxR01RRRLLLL : Box := [(56593902016227524,61310060517579817),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13422847904844584),(-8250754485201513,-6278097864483854),(-2544723661224621,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR01RRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01RRRLLLR : Box := [(56593902016227524,61310060517579817),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13422847904844584),(-6278097864483854,-4305441243766195),(-2544723661224621,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR01RRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR01RRRLLR : Box := [(61310060517579817,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13422847904844584),(-8250754485201513,-4305441243766195),(-2544723661224621,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR01RRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 7]⟩,.terminal⟩] .done
def boxR01RRRLR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13422847904844584),(-8250754485201513,-4305441243766195),(-2544723661224621,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 10]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) .done (.branch (2,1) .done .done)))
def boxR01RRRR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(13422847904844584,15966908636204056),(-8250754485201513,-4305441243766195),(-2544723661224621,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 7]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,191004419304767886),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 10, 11]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR03L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,191004419304767886),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 10, 11]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR04L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(183930181552739446,191004419304767886),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR04RL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(191004419304767886,194541538180782106),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR04RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR04RRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(194541538180782106,196310097618789216),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR04RRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR04RRRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR04RRRLL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]
def ruleR04RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 2, 1, 3, 4, 7, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done
def boxR04RRRLR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def ruleR04RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 10]⟩,.terminal⟩] .done
def boxR04RRRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR04RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 1, 3, 10, 11]⟩,(.cut 1 7 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RRL,boxR01RRL),(ruleR01RRRLLLL,boxR01RRRLLLL),(ruleR01RRRLLLR,boxR01RRRLLLR),(ruleR01RRRLLR,boxR01RRRLLR),(ruleR01RRRLR,boxR01RRRLR),(ruleR01RRRR,boxR01RRRR),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR04RL,boxR04RL),(ruleR04RRL,boxR04RRL),(ruleR04RRRLL,boxR04RRRLL),(ruleR04RRRLR,boxR04RRRLR),(ruleR04RRRR,boxR04RRRR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((193,182,0,0),boxR00),((193,188,0,0),boxR01),((193,337,3,0),boxR02),((193,337,4,0),boxR03),((193,337,5,0),boxR04)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 193 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 193 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (193,182,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit
theorem geometryR01RRRLLLL : EfficientHigh.check ruleR01RRRLLLL boxR01RRRLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLLL boxR01RRRLLLL).symm.trans geometryR01RRRLLLL) hit
theorem geometryR01RRRLLLR : EfficientHigh.check ruleR01RRRLLLR boxR01RRRLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLLR boxR01RRRLLLR).symm.trans geometryR01RRRLLLR) hit
theorem areaR01RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLLL 4 hit with left | right
  · exact areaR01RRRLLLL p w left
  · exact areaR01RRRLLLR p w right
theorem geometryR01RRRLLR : EfficientHigh.check ruleR01RRRLLR boxR01RRRLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLR boxR01RRRLLR).symm.trans geometryR01RRRLLR) hit
theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLL 0 hit with left | right
  · exact areaR01RRRLLL p w left
  · exact areaR01RRRLLR p w right
theorem geometryR01RRRLR : EfficientHigh.check ruleR01RRRLR boxR01RRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLR boxR01RRRLR).symm.trans geometryR01RRRLR) hit
theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 8 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right
theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 3 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (193,188,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (193,337,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (193,337,4,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit
theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit
theorem geometryR04RRRLL : EfficientHigh.check ruleR04RRRLL boxR04RRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLL boxR04RRRLL).symm.trans geometryR04RRRLL) hit
theorem geometryR04RRRLR : EfficientHigh.check ruleR04RRRLR boxR04RRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLR boxR04RRRLR).symm.trans geometryR04RRRLR) hit
theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRL 8 hit with left | right
  · exact areaR04RRRLL p w left
  · exact areaR04RRRLR p w right
theorem geometryR04RRRR : EfficientHigh.check ruleR04RRRR boxR04RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRR boxR04RRRR).symm.trans geometryR04RRRR) hit
theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 7 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (193,337,5,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
end FifthStrict.CloudMiddle.LateFirstP0193B000
