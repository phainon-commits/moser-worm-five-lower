import Cloud.Late.Part0241Holes
import Cloud.Middle.LateFirstP0241B001
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0241
def b144 : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10427758516275391),(5439393586742556,6119317785085375),(-5381801554707744,-4305441243766195)]
def b145 : Box := [(68384298269608258,70742377520284405),(99039328528398163,106113566280426603),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]
private def batchRows_Part0241B009 : List (LatePlan × Box) := [((.land b144 (241,1176,0,0)),b144)]
private theorem batchOK_Part0241B009 : checkLateBatch batchRows_Part0241B009 = true := by native_decide
theorem row144 : Reaches b144 := reaches_of_batch batchOK_Part0241B009 0 rfl
theorem row145 : Reaches b145 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0241B001.areaR07
def batch009 : List (WormCoverage.Historical.Later.SourceId × Box) := [((241,1176,0,0),b144),((241,1176,1,0),b145)]
theorem batchGood009 : Good batch009 :=
  goodCons _ _ (row144) (goodCons _ _ (row145) (goodNil))
end Part0241
end FifthStrict.CloudLate
