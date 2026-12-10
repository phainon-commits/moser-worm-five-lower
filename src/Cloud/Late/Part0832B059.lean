import Cloud.Late.Part0832Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0832
def b944 : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6298665984126040,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def b945 : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6328238420719206,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def b946 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
private def batchRows_Part0832B059 : List (LatePlan × Box) := [((.land b944 (832,4713,1,0)),b944),((.land b945 (832,4713,2,0)),b945),((.land b946 (832,4713,3,0)),b946)]
private theorem batchOK_Part0832B059 : checkLateBatch batchRows_Part0832B059 = true := by native_decide
theorem row944 : Reaches b944 := reaches_of_batch batchOK_Part0832B059 0 rfl
theorem row945 : Reaches b945 := reaches_of_batch batchOK_Part0832B059 1 rfl
theorem row946 : Reaches b946 := reaches_of_batch batchOK_Part0832B059 2 rfl
def batch059 : List (WormCoverage.Historical.Later.SourceId × Box) := [((832,4713,1,0),b944),((832,4713,2,0),b945),((832,4713,3,0),b946)]
theorem batchGood059 : Good batch059 :=
  goodCons _ _ (row944) (goodCons _ _ (row945) (goodCons _ _ (row946) (goodNil)))
end Part0832
end FifthStrict.CloudLate
