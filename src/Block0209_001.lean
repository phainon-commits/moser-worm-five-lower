import CropIntegerSnapshot
set_option maxHeartbeats 0
set_option maxRecDepth 65536
open WormCoverage WormCoverage.Historical.Later
namespace FifthStrict.CropIntegerSnapshot.Block0209_001
def sourceRows : List Entry := [((209,1106,2,0),[(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(222838489188895868,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)])]
def targetRows : List Entry := []
def source : Ledger := ledger sourceRows
def target : Ledger := ledger targetRows
end FifthStrict.CropIntegerSnapshot.Block0209_001
