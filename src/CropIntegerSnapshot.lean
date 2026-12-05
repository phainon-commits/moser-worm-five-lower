import CropSnapshot
open WormCoverage WormCoverage.Historical.Later
namespace FifthStrict.CropIntegerSnapshot
abbrev Entry := Endpoint.Key × Box
def ledger (rows : List Entry) : Ledger := fun key =>
  rows.findSome? fun item => if item.1 = key then some item.2 else none
def parseEntries (s : String) : List Entry :=
  let rec go : List String → List Entry → List Entry
    | a::b::c::d::x0::y0::x1::y1::x2::y2::x3::y3::x4::y4::x5::y5::x6::y6::x7::y7::x8::y8::rest, acc =>
        let e : Entry := ((a.toNat!, b.toNat!, c.toNat!, d.toNat!),
          [(x0.toInt!, y0.toInt!),(x1.toInt!, y1.toInt!),(x2.toInt!, y2.toInt!),
           (x3.toInt!, y3.toInt!),(x4.toInt!, y4.toInt!),(x5.toInt!, y5.toInt!),
           (x6.toInt!, y6.toInt!),(x7.toInt!, y7.toInt!),(x8.toInt!, y8.toInt!)])
        go rest (e :: acc)
    | _, acc => acc.reverse
  if s.isEmpty then [] else go (s.splitOn ",") []
end FifthStrict.CropIntegerSnapshot
