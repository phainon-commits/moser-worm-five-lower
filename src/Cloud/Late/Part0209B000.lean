import Cloud.Late.Part0209Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0209
def b0 : Box := [(63668139768255964,66026219018932111),(77816615272312842,84890853024341283),(224607048626902978,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-5635631635465747),(-5439393586742557,0),(-12916323731298583,-8986958997151678),(0,1359848396685639),(-2152720621883098,0)]
def b1 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(222838489188895868,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
private def batchRows_Part0209B000 : List (LatePlan × Box) := [((.land b0 (209,1106,0,0)),b0),((.land b1 (209,1106,2,0)),b1)]
private theorem batchOK_Part0209B000 : checkLateBatch batchRows_Part0209B000 = true := by native_decide
theorem row0 : Reaches b0 := reaches_of_batch batchOK_Part0209B000 0 rfl
theorem row1 : Reaches b1 := reaches_of_batch batchOK_Part0209B000 1 rfl
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((209,1106,0,0),b0),((209,1106,2,0),b1)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodNil))
end Part0209
end FifthStrict.CloudLate
