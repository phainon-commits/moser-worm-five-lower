import Cloud.Late.Part0609Holes
import Cloud.Middle.LateFirstP0609B001
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0609
def b368 : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,9584308525390757),(-12694375533022659,-8610882487532389),(-5439393586742557,0),(-6103988702889711,0)]
def b369 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,0),(-8610882487532389,0)]
def b370 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,0),(-8610882487532389,0)]
private def batchRows_Part0609B023 : List (LatePlan × Box) := [((.land b368 (609,1906,0,0)),b368)]
private theorem batchOK_Part0609B023 : checkLateBatch batchRows_Part0609B023 = true := by native_decide
theorem row368 : Reaches b368 := reaches_of_batch batchOK_Part0609B023 0 rfl
theorem row369 : Reaches b369 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0609B001.areaR14
theorem row370 : Reaches b370 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0609B001.areaR15
def batch023 : List (WormCoverage.Historical.Later.SourceId × Box) := [((609,1906,0,0),b368),((609,1906,1,0),b369),((609,1906,3,0),b370)]
theorem batchGood023 (stop : Holes) : Good batch023 :=
  goodCons _ _ (row368) (goodCons _ _ (row369) (goodCons _ _ (row370) (goodNil)))
end Part0609
end FifthStrict.CloudLate
