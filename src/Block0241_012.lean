import CropIntegerSnapshot
set_option maxHeartbeats 0
set_option maxRecDepth 65536
open WormCoverage WormCoverage.Historical.Later
namespace FifthStrict.CropIntegerSnapshot.Block0241_012
def sourceRows : List Entry := [((241,1176,1,0),[(68384298269608258,70742377520284405),(99039328528398163,106113566280426603),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)])]
def targetRows : List Entry := []
def source : Ledger := ledger sourceRows
def target : Ledger := ledger targetRows
end FifthStrict.CropIntegerSnapshot.Block0241_012
