import CropIntegerSnapshot
set_option maxHeartbeats 0
set_option maxRecDepth 65536
open WormCoverage WormCoverage.Historical.Later
namespace FifthStrict.CropIntegerSnapshot.Block0641_002
def sourceRows : List Entry := [((641,1102,1,0),[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(224607048626902978,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)])]
def targetRows : List Entry := []
def source : Ledger := ledger sourceRows
def target : Ledger := ledger targetRows
end FifthStrict.CropIntegerSnapshot.Block0641_002
