import CropIntegerSnapshot
set_option maxHeartbeats 0
set_option maxRecDepth 65536
open WormCoverage WormCoverage.Historical.Later
namespace FifthStrict.CropIntegerSnapshot.Block0832_060
def sourceRows : List Entry := [((832,4713,3,0),[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)])]
def targetRows : List Entry := []
def source : Ledger := ledger sourceRows
def target : Ledger := ledger targetRows
end FifthStrict.CropIntegerSnapshot.Block0832_060
