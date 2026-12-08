import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P143L518S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(0,28296951008113761),(219301370312881648,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]
def packet : CropRoute.Packet := ⟨#[.land 143 518 0 0,.corner [4,32074415926279168,5,0,2,1,4,11,0,26858476978959872,5,0,1,9,4,8,0,7908762185370368,5,0,5,1,4,8,0,5215938947318528,5,0,5,1,9,4,0] [0]],[0,1,-5,13310449947648434]⟩
def localLedger : Ledger := fun key => if key = (143,518,0,0) then some [(9432317002704587,14148475504056880),(0,28296951008113761),(219301370312881648,226375608064910089),(-10878787173485114,0),(8610882487532388,13310449947648434),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)] else (none)
end FifthStrict.CloudRoute.Crop.P143L518S0O0
namespace FifthStrict.CloudRoute.Crop.P143L518S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,5,6,1,9,4,10,11,2,0,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,5,1,9,7,4,8,11,2,0,4,1,1,5,1,0,0] [8,0,0],.corner [1,72057594037927936,7,0,5,1,9,4,10,11,1,1,0] [0],.corner [1,72057594037927936,8,0,5,1,9,7,4,10,11,2,3,7,1,1,7,1,0,0] [5,6,0,10,2,1,0,8,12,0,0,0,0,0,0]],[0,1,-7,8610882487532388,2,3,-7,8610882487532388,-2,14148475504056880]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P143L518S1O0
namespace FifthStrict.CloudRoute.Crop.P143L518S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(28296951008113761,56593902016227522),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [4,20820615846774016,5,2,12,9,4,11,0,24860495217898240,5,0,2,1,4,11,0,16663189730667008,5,0,1,9,4,8,0,9713293242588672,5,0,5,1,4,8,0] [2,1,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P143L518S2O0
namespace FifthStrict.CloudRoute.Crop.P143L521S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(7074237752028440,14148475504056880),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-679924198342820,0),(12916323731298582,13992684042240130)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,1,4,10,0] [0],.corner [2,60932193916626432,5,11,2,1,4,10,0,11125400121301504,5,2,12,9,10,8,0] [0],.corner [2,10855088110020608,5,2,12,1,10,8,0,61202505927907328,5,11,2,1,4,10,0] [12,0,0]],[0,1,-3,201615775932810547,2,-2,10611356628042660]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P143L521S0O0
namespace FifthStrict.CloudRoute.Crop.P143L521S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(0,7074237752028440),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-679924198342820,0),(12916323731298582,13992684042240130)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,1,4,10,0] [0],.land 143 521 1 0],[0,1,-5,6042991949536604]⟩
def localLedger : Ledger := fun key => if key = (143,521,1,0) then some [(4716158501352293,9432317002704587),(0,7074237752028440),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(6042991949536604,8610882487532388),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-679924198342820,0),(12916323731298582,13992684042240130)] else (none)
end FifthStrict.CloudRoute.Crop.P143L521S1O0
namespace FifthStrict.CloudRoute.Crop.P143L647S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(84890853024341283,99039328528398163),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,5,1,4,10,11,1,1,0] [0],.land 143 647 0 0,.corner [1,72057594037927936,6,11,2,12,1,9,4,2,2,4,1,1,1,1,0,0] [0]],[0,1,-7,4394044702547111,2,-5,3892962678790824]⟩
def localLedger : Ledger := fun key => if key = (143,647,0,0) then some [(4716158501352293,7074237752028440),(84890853024341283,99039328528398163),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(0,3892962678790824),(-21757574346970227,-16318180760227671),(4394044702547111,8610882487532388),(-8159090380113836,-5439393586742557),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P143L647S0O0
namespace FifthStrict.CloudRoute.Crop.P143L647S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,5,1,4,10,11,1,1,0] [0],.land 143 647 1 0,.corner [1,72057594037927936,6,11,2,12,1,9,4,2,2,4,1,1,1,1,0,0] [0]],[0,1,-7,4443708237509931,2,-5,4221577012945152]⟩
def localLedger : Ledger := fun key => if key = (143,647,1,0) then some [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(0,4221577012945152),(-16318180760227671,-10878787173485114),(4443708237509931,8610882487532388),(-8159090380113836,-5439393586742557),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P143L647S1O0
namespace FifthStrict.CloudRoute.Crop.P143L647S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,5,1,4,10,11,1,1,0] [0],.land 143 647 2 0],[0,1,-7,1038843524605701]⟩
def localLedger : Ledger := fun key => if key = (143,647,2,0) then some [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(1038843524605701,8610882487532388),(-8159090380113836,-5439393586742557),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P143L647S2O0
namespace FifthStrict.CloudRoute.Crop.P143L647S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,3,12,1,6,7,8,2,0,4,1,1,3,1,0,0] [0],.corner [1,72057594037927936,6,11,2,12,1,9,4,2,2,4,1,1,1,1,0,0] [0],.land 143 647 4 0],[0,1,2,-9,152752011297241,1,-7,16305439536449884,-5,3052237185536762]⟩
def localLedger : Ledger := fun key => if key = (143,647,4,0) then some [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(3052237185536762,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,16305439536449884),(-8159090380113836,-5439393586742557),(152752011297241,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P143L647S4O0
namespace FifthStrict.CloudRoute.Crop.P143L647S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,1,6,7,4,10,11,2,1,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,6,11,2,12,1,9,4,2,2,4,1,1,1,1,0,0] [0],.land 143 647 5 0],[0,1,2,-9,2234235775138503,1,-7,15893890514437603,-5,5139247046264792]⟩
def localLedger : Ledger := fun key => if key = (143,647,5,0) then some [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(5139247046264792,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15893890514437603),(-8159090380113836,-5439393586742557),(2234235775138503,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P143L647S5O0
namespace FifthStrict.CloudRoute.Crop.P143L647S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,3,12,1,6,7,11,2,1,4,1,1,12,1,0,0] [0],.corner [1,72057594037927936,6,11,2,12,1,9,4,2,2,4,1,1,1,1,0,0] [0],.land 143 647 7 0],[0,1,2,-9,1315512980369967,-5,4217188705468241]⟩
def localLedger : Ledger := fun key => if key = (143,647,7,0) then some [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(4217188705468241,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(1315512980369967,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P143L647S7O0
namespace FifthStrict.CloudRoute.Crop.P143L647S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,12,1,9,4,2,2,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,2,1,6,7,11,0] [2,0,6,10,0,0,0],.land 143 647 9 0],[0,1,0,2,-9,4659406880654946,0,-7,14484234287457082,0,-6,-12811574327421587,-5,7519123468744934,-4,-25072411022459411]⟩
def localLedger : Ledger := fun key => if key = (143,647,9,0) then some [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-25072411022459411,-21757574346970227),(7519123468744934,8610882487532388),(-16318180760227671,-12811574327421587),(12916323731298582,14484234287457082),(-8159090380113836,-5439393586742557),(4659406880654946,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P143L647S9O0
namespace FifthStrict.CloudRoute.Crop.P143L647S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,3,1,9,7,10,11,2,0,3,1,1,3,1,0,0] [0],.land 143 647 10 0,.corner [1,72057594037927936,6,11,2,12,1,9,4,2,2,4,1,1,1,1,0,0] [0]],[0,1,2,-9,13667379313379966,2,-7,15299084619268063,-5,4801271710068997]⟩
def localLedger : Ledger := fun key => if key = (143,647,10,0) then some [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(4801271710068997,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15299084619268063),(-8159090380113836,-5439393586742557),(8610882487532388,13667379313379966)] else (none)
end FifthStrict.CloudRoute.Crop.P143L647S10O0
namespace FifthStrict.CloudRoute.Crop.P143L647S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,2,3,12,1,6,7,4,10,11,2,0,4,1,1,3,1,0,2,0,4,1,1,7,1,0,0] [0],.land 143 647 11 0],[0,1,-5,2535137479201784]⟩
def localLedger : Ledger := fun key => if key = (143,647,11,0) then some [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(2535137479201784,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P143L647S11O0
namespace FifthStrict.CloudRoute.Crop.P143L1173S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,5,1,7,11,0] [0],.corner [1,72057594037927936,4,2,1,4,11,0] [0],.corner [3,45137517422483200,4,2,1,4,11,0,16665703761139456,6,7,11,2,5,12,1,0,10254372854305280,6,4,11,2,5,12,1,0] [0]],[0,1,1,2,1,-9,9687242798473936,-8,-6119317785085377,-3,215764251436867428,-2,88427971900355503]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P143L1173S0O0
namespace FifthStrict.CloudRoute.Crop.P143L1173S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(91965090776369723,99039328528398163),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.land 143 1173 1 0,.corner [1,72057594037927936,5,2,0,1,4,11,0] [0]],[0,1,-5,11465234387746254]⟩
def localLedger : Ledger := fun key => if key = (143,1173,1,0) then some [(0,4716158501352293),(91965090776369723,99039328528398163),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,11465234387746254),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)] else (none)
end FifthStrict.CloudRoute.Crop.P143L1173S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0143Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P143L518S0O0.localLedger,P143L518S0O0.packet,P143L518S0O0.box),(P143L518S1O0.localLedger,P143L518S1O0.packet,P143L518S1O0.box),(P143L518S2O0.localLedger,P143L518S2O0.packet,P143L518S2O0.box),(P143L521S0O0.localLedger,P143L521S0O0.packet,P143L521S0O0.box),(P143L521S1O0.localLedger,P143L521S1O0.packet,P143L521S1O0.box),(P143L647S0O0.localLedger,P143L647S0O0.packet,P143L647S0O0.box),(P143L647S1O0.localLedger,P143L647S1O0.packet,P143L647S1O0.box),(P143L647S2O0.localLedger,P143L647S2O0.packet,P143L647S2O0.box),(P143L647S4O0.localLedger,P143L647S4O0.packet,P143L647S4O0.box),(P143L647S5O0.localLedger,P143L647S5O0.packet,P143L647S5O0.box),(P143L647S7O0.localLedger,P143L647S7O0.packet,P143L647S7O0.box),(P143L647S9O0.localLedger,P143L647S9O0.packet,P143L647S9O0.box),(P143L647S10O0.localLedger,P143L647S10O0.packet,P143L647S10O0.box),(P143L647S11O0.localLedger,P143L647S11O0.packet,P143L647S11O0.box),(P143L1173S0O0.localLedger,P143L1173S0O0.packet,P143L1173S0O0.box),(P143L1173S1O0.localLedger,P143L1173S1O0.packet,P143L1173S1O0.box)]
private theorem batchOK_Part0143Block0000 : CropRoute.batchPackets batchRows_Part0143Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P143L518S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L518S0O0
namespace FifthStrict.CloudRoute.Crop.P143L518S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L518S1O0
namespace FifthStrict.CloudRoute.Crop.P143L518S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L518S2O0
namespace FifthStrict.CloudRoute.Crop.P143L521S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L521S0O0
namespace FifthStrict.CloudRoute.Crop.P143L521S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L521S1O0
namespace FifthStrict.CloudRoute.Crop.P143L647S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L647S0O0
namespace FifthStrict.CloudRoute.Crop.P143L647S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L647S1O0
namespace FifthStrict.CloudRoute.Crop.P143L647S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L647S2O0
namespace FifthStrict.CloudRoute.Crop.P143L647S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L647S4O0
namespace FifthStrict.CloudRoute.Crop.P143L647S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L647S5O0
namespace FifthStrict.CloudRoute.Crop.P143L647S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L647S7O0
namespace FifthStrict.CloudRoute.Crop.P143L647S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L647S9O0
namespace FifthStrict.CloudRoute.Crop.P143L647S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L647S10O0
namespace FifthStrict.CloudRoute.Crop.P143L647S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L647S11O0
namespace FifthStrict.CloudRoute.Crop.P143L1173S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L1173S0O0
namespace FifthStrict.CloudRoute.Crop.P143L1173S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0143Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0143Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P143L1173S1O0
