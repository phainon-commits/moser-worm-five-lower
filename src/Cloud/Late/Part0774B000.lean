import Cloud.Late.Part0774Holes
import Cloud.Middle.LateFirstP0774B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0774
def b0 : Box := [(11790396253380733,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(0,3235005508206445),(-10878787173485114,-5439393586742557),(0,6784874599896959)]
def b1 : Box := [(11790396253380733,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4599436227440941),(-10878787173485114,-5439393586742557),(0,6662150429187202)]
def b2 : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,6016213185864289),(-5439393586742557,0),(0,7641753244006502)]
private def batchRows_Part0774B000 : List (LatePlan × Box) := [((.land b1 (774,53,1,0)),b1),((.fork 0 (11790396253380733) (.geometry (.corner [⟨⟨72057594037927936,[2,3,1,4,0]⟩,.terminal⟩] .done)) (.fork 4 (-3229080932824647) (.geometry (.corner [⟨⟨72057594037927936,[2,3,1,4,0]⟩,.terminal⟩] .done)) (.fork 3 (-23117422743655867) (.fork 5 (-16318180760227671) (.fork 0 (12969435878718806) (.geometry (.corner [⟨⟨72057594037927936,[2,3,1,4,0]⟩,.terminal⟩] .done)) (.fork 4 (-2690900777353873) (.geometry (.corner [⟨⟨72057594037927936,[2,3,1,4,0]⟩,.terminal⟩] .done)) (.fork 3 (-23797346941998687) (.fork 8 (3820876622003251) (.fork 1 (346637649849393573) (.fork 2 (7074237752028440) (.fork 6 (3008106592932144) (.geometry (.corner [⟨⟨72057594037927936,[2,7,10,1,11,8,4,5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done)) (.geometry (.corner [⟨⟨72057594037927936,[2,3,10,1,11,8,4,5]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] .done))) (.fork 6 (3008106592932144) (.geometry (.corner [⟨⟨72057594037927936,[2,7,1,11,4,5]⟩,(.rotate 3 .terminal)⟩] .done)) (.geometry (.corner [⟨⟨72057594037927936,[2,3,1,11,8,4,5]⟩,.terminal⟩] .done)))) (.geometry (.corner [⟨⟨72057594037927936,[2,3,1,8,4,5]⟩,.terminal⟩] .done))) (.geometry (.corner [⟨⟨72057594037927936,[2,3,1,11,4,5]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done))) (.geometry (.corner [⟨⟨72057594037927936,[2,3,1,4,0]⟩,.terminal⟩] .done))))) (.geometry (.corner [⟨⟨72057594037927936,[2,7,1,8,4]⟩,.terminal⟩] .done))) (.geometry (.corner [⟨⟨72057594037927936,[2,3,1,4,0]⟩,.terminal⟩] .done))))),b2)]
private theorem batchOK_Part0774B000 : checkLateBatch batchRows_Part0774B000 = true := by native_decide
theorem row0 : Reaches b0 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0774B000.areaR00
theorem row1 : Reaches b1 := reaches_of_batch batchOK_Part0774B000 0 rfl
theorem row2 : Reaches b2 := reaches_of_batch batchOK_Part0774B000 1 rfl
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((774,53,0,0),b0),((774,53,1,0),b1),((774,53,2,0),b2)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodCons _ _ (row2) (goodNil)))
end Part0774
end FifthStrict.CloudLate
