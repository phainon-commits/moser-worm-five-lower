import Cloud.Late.Part0001Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0001
def b16 : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,8842797190035550),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,-398897149651101),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def b17 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def b18 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
private def batchRows_Part0001B001 : List (LatePlan × Box) := [((.land b16 (1,1836,0,0)),b16),((.land b17 (1,1836,1,0)),b17),((.land b18 (1,1836,2,0)),b18)]
private theorem batchOK_Part0001B001 : checkLateBatch batchRows_Part0001B001 = true := by native_decide
theorem row16 : Reaches b16 := reaches_of_batch batchOK_Part0001B001 0 rfl
theorem row17 : Reaches b17 := reaches_of_batch batchOK_Part0001B001 1 rfl
theorem row18 : Reaches b18 := reaches_of_batch batchOK_Part0001B001 2 rfl
def batch001 : List (WormCoverage.Historical.Later.SourceId × Box) := [((1,1836,0,0),b16),((1,1836,1,0),b17),((1,1836,2,0),b18)]
theorem batchGood001 : Good batch001 :=
  goodCons _ _ (row16) (goodCons _ _ (row17) (goodCons _ _ (row18) (goodNil)))
end Part0001
end FifthStrict.CloudLate
