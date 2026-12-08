import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P655L2245S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5895198126690366),(325414936593308252,332489174345336692),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,7,12,1,4,11,2,0,3,1,1,7,1,0,0] [0],.land 655 2245 0 0,.corner [1,72057594037927936,6,12,1,9,4,11,2,0] [0]],[0,1,-7,5783988854102616,2,-5,6886796463783906]⟩
def localLedger : Ledger := fun key => if key = (655,2245,0,0) then some [(4716158501352293,5895198126690366),(325414936593308252,332489174345336692),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,6886796463783906),(-13598483966856393,-10878787173485114),(5783988854102616,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P655L2245S0O0
namespace FifthStrict.CloudRoute.Crop.P655L2245S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,3086679895671040,6,12,1,8,5,6,2,0,67336464206296320,6,12,1,9,4,11,2,0,1634449935960576,5,2,12,1,5,6,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P655L2245S3O0
namespace FifthStrict.CloudRoute.Crop.P655L2687S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(223722768907899423,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11301783264886259),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(3767261088295419,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 655 2687 0 0,.corner [1,72057594037927936,6,2,0,12,1,8,5,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,17121388746569944]⟩
def localLedger : Ledger := fun key => if key = (655,2687,0,0) then some [(0,4716158501352293),(311266461089251372,318340698841279812),(223722768907899423,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11301783264886259),(-13598483966856393,-10878787173485114),(12916323731298582,17121388746569944),(-2719696793371279,0),(3767261088295419,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P655L2687S0O0
namespace FifthStrict.CloudRoute.Crop.P655L2687S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(223722768907899423,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11301783264886259),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(3767261088295419,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,12,1,4,11,0] [0],.corner [1,72057594037927936,4,0,12,1,4,0] [0],.corner [1,72057594037927936,5,0,12,1,4,11,0] [0],.corner [1,72057594037927936,9,0,2,7,12,1,8,4,5,11,2,3,8,1,1,1,1,2,2,5,1,1,4,1,0,0,0] [0],.corner [1,72057594037927936,7,0,2,12,1,8,5,11,2,2,5,1,1,1,1,0,0] [0]],[0,1,2,3,4,-7,15069044353181679,-1,2358079250676146,-9,4036351166030806,-4,-19037877553598949,0,2,-4,-19037877553598949,-2,314803579965265592]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P655L2687S1O0
namespace FifthStrict.CloudRoute.Crop.P655L2687S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,12,1,4,5,0] [0],.corner [1,72057594037927936,4,0,12,1,4,0] [0],.corner [1,72057594037927936,5,0,12,1,4,11,0] [0],.corner [1,72057594037927936,5,0,12,1,4,5,0] [1,0,0],.corner [1,72057594037927936,5,0,2,12,1,4,0] [0]],[0,1,2,1,1,0,3,4,-1,3537118876014219,-1,2358079250676146,-9,4036351166030806,-3,223722768907899423,-8,-2719696793371279,-9,3767261088295419,1,-5,11301783264886259,-6,-13598483966856393,0,-2,314803579965265592]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P655L2687S2O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(282969510081137611,297117985585194491),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,4,10,11,2,12,1,2,0,3,1,1,4,1,0,0] [0],.corner [1,72057594037927936,7,0,2,3,1,9,5,6,1,1,0] [0],.corner [1,72057594037927936,7,0,2,7,1,9,5,6,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,3,1,9,5,6,1,4,0] [0],.corner [1,72057594037927936,8,0,2,3,1,9,5,10,6,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,7,1,5,0] [0],.corner [1,72057594037927936,5,0,2,1,9,5,0] [0]],[0,0,1,2,-5,4305441243766194,-8,-679924198342820,-8,-1359848396685640,3,-7,12916323731298582,0,0,4,5,-5,4305441243766194,-8,-679924198342820,-8,-1359848396685640,6,-7,12916323731298582,-2,290043747833166051]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P655L3141S0O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(282969510081137611,297117985585194491),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [2,59892518197409536,7,9,4,10,11,2,12,1,0,12165075840518400,6,0,2,1,9,5,6,0] [0],.corner [1,72057594037927936,8,0,2,3,1,9,4,5,6,1,7,0] [0],.corner [1,72057594037927936,7,0,2,3,1,9,5,6,1,4,0] [0]],[0,1,2,-7,12916323731298582,-2,290043747833166051]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P655L3141S1O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(282969510081137611,297117985585194491),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 3141 2 0,.corner [1,72057594037927936,5,0,2,3,1,5,0] [0]],[0,1,-7,13876611508036016]⟩
def localLedger : Ledger := fun key => if key = (655,3141,2,0) then some [(4716158501352293,9432317002704587),(282969510081137611,297117985585194491),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13876611508036016),(-5439393586742557,0),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3141S2O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 3141 3 0,.corner [1,72057594037927936,5,0,2,1,9,5,0] [0]],[0,1,-7,16488579676304801]⟩
def localLedger : Ledger := fun key => if key = (655,3141,3,0) then some [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488579676304801),(-5439393586742557,0),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3141S3O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 3141 4 0,.corner [1,72057594037927936,8,0,2,3,1,9,8,5,11,2,0,4,1,1,2,1,0,0] [0]],[0,1,-7,16488564544210053]⟩
def localLedger : Ledger := fun key => if key = (655,3141,4,0) then some [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488564544210053),(-5439393586742557,0),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3141S4O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 3141 8 0,.corner [1,72057594037927936,9,0,2,3,1,9,8,5,10,11,2,0,4,1,1,2,1,0,2,0,3,1,1,8,1,0,0] [0]],[0,1,-7,16853041222341117]⟩
def localLedger : Ledger := fun key => if key = (655,3141,8,0) then some [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-5439393586742557,0),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3141S8O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,2,3,1,9,8,5,10,11,1,2,0] [0],.land 655 3141 9 0,.corner [1,72057594037927936,8,0,2,3,1,8,5,10,11,1,4,0] [0]],[0,1,2,-7,16149024117071754,-5,227260284108399]⟩
def localLedger : Ledger := fun key => if key = (655,3141,9,0) then some [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-5439393586742557,0),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3141S9O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,3,1,8,5,10,11,1,2,0] [0],.land 655 3141 11 0],[0,1,-5,1663608085072449]⟩
def localLedger : Ledger := fun key => if key = (655,3141,11,0) then some [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(1663608085072449,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3141S11O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 3141 12 0,.corner [1,72057594037927936,8,0,2,3,1,8,5,10,11,1,4,0] [0]],[0,1,-7,16649649295681841]⟩
def localLedger : Ledger := fun key => if key = (655,3141,12,0) then some [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,16649649295681841),(-5439393586742557,0),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3141S12O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 3141 13 0,.corner [1,72057594037927936,8,0,2,3,1,8,5,10,11,1,4,0] [0]],[0,1,-7,16649649295681841]⟩
def localLedger : Ledger := fun key => if key = (655,3141,13,0) then some [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,16649649295681841),(-5439393586742557,0),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3141S13O0
namespace FifthStrict.CloudRoute.Crop.P655L3187S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 3187 0 0,.corner [1,72057594037927936,7,0,2,1,9,8,5,11,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,17111967216149485]⟩
def localLedger : Ledger := fun key => if key = (655,3187,0,0) then some [(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,17111967216149485),(-5439393586742557,0),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3187S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0655Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P655L2245S0O0.localLedger,P655L2245S0O0.packet,P655L2245S0O0.box),(P655L2245S3O0.localLedger,P655L2245S3O0.packet,P655L2245S3O0.box),(P655L2687S0O0.localLedger,P655L2687S0O0.packet,P655L2687S0O0.box),(P655L2687S1O0.localLedger,P655L2687S1O0.packet,P655L2687S1O0.box),(P655L2687S2O0.localLedger,P655L2687S2O0.packet,P655L2687S2O0.box),(P655L3141S0O0.localLedger,P655L3141S0O0.packet,P655L3141S0O0.box),(P655L3141S1O0.localLedger,P655L3141S1O0.packet,P655L3141S1O0.box),(P655L3141S2O0.localLedger,P655L3141S2O0.packet,P655L3141S2O0.box),(P655L3141S3O0.localLedger,P655L3141S3O0.packet,P655L3141S3O0.box),(P655L3141S4O0.localLedger,P655L3141S4O0.packet,P655L3141S4O0.box),(P655L3141S8O0.localLedger,P655L3141S8O0.packet,P655L3141S8O0.box),(P655L3141S9O0.localLedger,P655L3141S9O0.packet,P655L3141S9O0.box),(P655L3141S11O0.localLedger,P655L3141S11O0.packet,P655L3141S11O0.box),(P655L3141S12O0.localLedger,P655L3141S12O0.packet,P655L3141S12O0.box),(P655L3141S13O0.localLedger,P655L3141S13O0.packet,P655L3141S13O0.box),(P655L3187S0O0.localLedger,P655L3187S0O0.packet,P655L3187S0O0.box)]
private theorem batchOK_Part0655Block0001 : CropRoute.batchPackets batchRows_Part0655Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P655L2245S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L2245S0O0
namespace FifthStrict.CloudRoute.Crop.P655L2245S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L2245S3O0
namespace FifthStrict.CloudRoute.Crop.P655L2687S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L2687S0O0
namespace FifthStrict.CloudRoute.Crop.P655L2687S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L2687S1O0
namespace FifthStrict.CloudRoute.Crop.P655L2687S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L2687S2O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3141S0O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3141S1O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3141S2O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3141S3O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3141S4O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3141S8O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3141S9O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3141S11O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3141S12O0
namespace FifthStrict.CloudRoute.Crop.P655L3141S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3141S13O0
namespace FifthStrict.CloudRoute.Crop.P655L3187S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3187S0O0
