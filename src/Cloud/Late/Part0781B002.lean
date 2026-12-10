import Cloud.Late.Part0781Holes
import Cloud.Middle.LateFirstP0781B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0781
def b32 : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def b33 : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def b34 : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(8610882487532388,17080135773983230),(-21757574346970227,-10878787173485114),(507998111632047,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
private def batchRows_Part0781B002 : List (LatePlan × Box) := [((.fork 6 (4305441243766194) (.fork 6 (2152720621883097) (.fork 5 (-16318180760227671) (.fork 3 (-16318180760227671) (.fork 1 (445676978377791737) (.geometry (.corner [⟨⟨29498216643637248,[2,1,3,8,4,0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2,1,4,0]⟩,.terminal⟩] .done)) (.fork 6 (1076360310941548) (.fork 0 (61310060517579817) (.fork 8 (-4305441243766195) (.geometry (.corner [⟨⟨72057594037927936,[9,2,10,11,4]⟩,.terminal⟩] .done)) (.fork 4 (4305441243766194) (.geometry (.corner [⟨⟨72057594037927936,[0,5,2,1,8,4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done)) (.geometry (.corner [⟨⟨72057594037927936,[0,5,2,6,1,11,4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done))))) (.geometry (.corner [⟨⟨29498216643637248,[2,1,3,8,4,0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2,1,4,0]⟩,.terminal⟩] .done))) (.geometry (.corner [⟨⟨29498216643637248,[2,1,3,8,4,0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2,1,4,0]⟩,.terminal⟩] .done)))) (.geometry (.corner [⟨⟨72057594037927936,[0,5,9,2,1,3,8,4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)))) (.geometry (.corner [⟨⟨29498216643637248,[2,1,3,8,4,0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2,1,4,0]⟩,.terminal⟩] .done))) (.geometry (.corner [⟨⟨29498216643637248,[2,1,3,8,4,0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2,1,4,0]⟩,.terminal⟩] .done))) (.geometry (.corner [⟨⟨29498216643637248,[2,1,3,8,4,0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42559377394290688,[2,1,4,0]⟩,.terminal⟩] .done))),b33)]
private theorem batchOK_Part0781B002 : checkLateBatch batchRows_Part0781B002 = true := by native_decide
theorem row32 : Reaches b32 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0781B000.areaR05
theorem row33 : Reaches b33 := reaches_of_batch batchOK_Part0781B002 0 rfl
theorem row34 : Reaches b34 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0781B000.areaR06
def batch002 : List (WormCoverage.Historical.Later.SourceId × Box) := [((781,822,2,0),b32),((781,822,3,0),b33),((781,822,7,0),b34)]
theorem batchGood002 : Good batch002 :=
  goodCons _ _ (row32) (goodCons _ _ (row33) (goodCons _ _ (row34) (goodNil)))
end Part0781
end FifthStrict.CloudLate
