import CropSnapshot
open WormCoverage WormCoverage.Historical.Later
namespace FifthStrict.CropIntegerSnapshot
abbrev Entry := Endpoint.Key × Box
def ledger (rows : List Entry) : Ledger := fun key =>
  rows.findSome? fun item => if item.1 = key then some item.2 else none
end FifthStrict.CropIntegerSnapshot
