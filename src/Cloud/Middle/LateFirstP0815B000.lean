import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0815B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,2719696793371278),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 11, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (0,1) .done .done) .done))
def boxR01 : Box := [(0,18864634005409174),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01L : Box := [(0,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done) .done)
def boxR01R : Box := [(0,18864634005409174),(445676978377791737,452751216129820178),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR02 : Box := [(0,18864634005409174),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02L : Box := [(0,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02LL : Box := [(0,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02LLL : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02LLLL : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR02LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 8, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)
def boxR02LLLR : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR02LLLR : FullHigh.Rule := .corner [⟨⟨12971700912887296,[9, 6, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨55712646086588160,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨3373247038452480,[9, 6, 1, 4, 12]⟩,.terminal⟩] (.branch (2,3) .done .done)
def boxR02LLR : Box := [(0,18864634005409174),(442139859501777517,445676978377791737),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR02LR : Box := [(0,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR02R : Box := [(0,18864634005409174),(445676978377791737,452751216129820178),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR03 : Box := [(0,18864634005409174),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR03L : Box := [(0,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR03LL : Box := [(0,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR03LLL : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR03LLLL : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)
def boxR03LLLR : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) (.branch (0,3) .done .done) .done) .done))
def boxR03LLR : Box := [(0,18864634005409174),(442139859501777517,445676978377791737),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR03LR : Box := [(0,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR03R : Box := [(0,18864634005409174),(445676978377791737,452751216129820178),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR04 : Box := [(0,18864634005409174),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04L : Box := [(0,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LL : Box := [(0,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LLL : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LLLL : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LLLLL : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LLLLLL : Box := [(0,18864634005409174),(438602740625763297,440371300063770407),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LLLLLLL : Box := [(0,18864634005409174),(438602740625763297,440371300063770407),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LLLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def boxR04LLLLLLR : Box := [(0,18864634005409174),(438602740625763297,440371300063770407),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,4305441243766194),(1359848396685639,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LLLLLLR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR04LLLLLR : Box := [(0,18864634005409174),(440371300063770407,442139859501777517),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LLLLLR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR04LLLLR : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,4305441243766194),(2719696793371278,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LLLLR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR04LLLR : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LLLRL : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LLLRLL : Box := [(0,18864634005409174),(438602740625763297,440371300063770407),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LLLRLL : FullHigh.Rule := .corner [⟨⟨54979428266298624,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨4807628156161024,[9, 6, 1, 11, 4]⟩,.terminal⟩,⟨⟨4880816110318848,[0, 6, 1, 11, 4]⟩,.terminal⟩,⟨⟨7389721505149440,[0, 9, 6, 1, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (2,3) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (2,0) .done .done))) .done) .done) .done)
def boxR04LLLRLR : Box := [(0,18864634005409174),(440371300063770407,442139859501777517),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LLLRLR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR04LLLRR : Box := [(0,18864634005409174),(438602740625763297,442139859501777517),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LLLRR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR04LLR : Box := [(0,18864634005409174),(442139859501777517,445676978377791737),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR04LR : Box := [(0,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
def boxR04R : Box := [(0,18864634005409174),(445676978377791737,452751216129820178),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[1, 7, 8, 0, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02LLLL,boxR02LLLL),(ruleR02LLLR,boxR02LLLR),(ruleR02LLR,boxR02LLR),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03LLLL,boxR03LLLL),(ruleR03LLLR,boxR03LLLR),(ruleR03LLR,boxR03LLR),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04LLLLLLL,boxR04LLLLLLL),(ruleR04LLLLLLR,boxR04LLLLLLR),(ruleR04LLLLLR,boxR04LLLLLR),(ruleR04LLLLR,boxR04LLLLR),(ruleR04LLLRLL,boxR04LLLRLL),(ruleR04LLLRLR,boxR04LLLRLR),(ruleR04LLLRR,boxR04LLLRR),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((815,28,0,0),boxR00),((815,28,1,0),boxR01),((815,28,4,0),boxR02),((815,28,5,0),boxR03),((815,28,7,0),boxR04)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 815 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 815 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (815,28,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (815,28,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02LLLL : EfficientHigh.check ruleR02LLLL boxR02LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLL boxR02LLLL).symm.trans geometryR02LLLL) hit
theorem geometryR02LLLR : EfficientHigh.check ruleR02LLLR boxR02LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLR boxR02LLLR).symm.trans geometryR02LLLR) hit
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 4 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (815,28,4,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03LLLL : EfficientHigh.check ruleR03LLLL boxR03LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLL boxR03LLLL).symm.trans geometryR03LLLL) hit
theorem geometryR03LLLR : EfficientHigh.check ruleR03LLLR boxR03LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLR boxR03LLLR).symm.trans geometryR03LLLR) hit
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLL 4 hit with left | right
  · exact areaR03LLLL p w left
  · exact areaR03LLLR p w right
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (815,28,5,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LLLLLLL : EfficientHigh.check ruleR04LLLLLLL boxR04LLLLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LLLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLLLLL boxR04LLLLLLL).symm.trans geometryR04LLLLLLL) hit
theorem geometryR04LLLLLLR : EfficientHigh.check ruleR04LLLLLLR boxR04LLLLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04LLLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLLLLR boxR04LLLLLLR).symm.trans geometryR04LLLLLLR) hit
theorem areaR04LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLLLL 5 hit with left | right
  · exact areaR04LLLLLLL p w left
  · exact areaR04LLLLLLR p w right
theorem geometryR04LLLLLR : EfficientHigh.check ruleR04LLLLLR boxR04LLLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLLLR boxR04LLLLLR).symm.trans geometryR04LLLLLR) hit
theorem areaR04LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLLL 1 hit with left | right
  · exact areaR04LLLLLL p w left
  · exact areaR04LLLLLR p w right
theorem geometryR04LLLLR : EfficientHigh.check ruleR04LLLLR boxR04LLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLLR boxR04LLLLR).symm.trans geometryR04LLLLR) hit
theorem areaR04LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLL 5 hit with left | right
  · exact areaR04LLLLL p w left
  · exact areaR04LLLLR p w right
theorem geometryR04LLLRLL : EfficientHigh.check ruleR04LLLRLL boxR04LLLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRLL boxR04LLLRLL).symm.trans geometryR04LLLRLL) hit
theorem geometryR04LLLRLR : EfficientHigh.check ruleR04LLLRLR boxR04LLLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR04LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRLR boxR04LLLRLR).symm.trans geometryR04LLLRLR) hit
theorem areaR04LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLRL 1 hit with left | right
  · exact areaR04LLLRLL p w left
  · exact areaR04LLLRLR p w right
theorem geometryR04LLLRR : EfficientHigh.check ruleR04LLLRR boxR04LLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR04LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRR boxR04LLLRR).symm.trans geometryR04LLLRR) hit
theorem areaR04LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLR 5 hit with left | right
  · exact areaR04LLLRL p w left
  · exact areaR04LLLRR p w right
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLL 4 hit with left | right
  · exact areaR04LLLL p w left
  · exact areaR04LLLR p w right
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (815,28,7,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
end FifthStrict.CloudMiddle.LateFirstP0815B000
