import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P655L3783S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,1,5,4,11,2,0,3,1,1,2,1,0,0] [6,0,0],.corner [1,72057594037927936,5,0,12,1,10,11,0] [0],.corner [1,72057594037927936,7,0,2,12,1,5,4,11,2,0,3,1,1,2,1,0,0] [6,2,0,10,0,0,0],.corner [1,72057594037927936,7,0,2,12,1,5,4,11,2,0,3,1,1,2,1,0,0] [6,2,0,10,0,5,9,0,0,0,0]],[0,1,2,-9,8610882487532388,-3,194541538180782106,0,3,2,-9,8610882487532388,-3,194541538180782106,-1,66026219018932111,0,3,2,-9,8610882487532388,-3,194541538180782106,0,4,2,-9,8610882487532388,-3,194541538180782106,-1,66026219018932111,-2,268821034577080730]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P655L3783S15O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-20397725950284588),(0,8610882487532388),(-16318180760227671,-10878787173485114),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,12,1,10,0] [0],.corner [1,72057594037927936,8,11,2,7,1,8,5,4,10,2,1,5,1,1,7,1,0,0] [0]],[0,1,-3,205152894808824767]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P655L3880S0O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-20397725950284588),(0,8610882487532388),(-21757574346970227,-16318180760227671),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,12,1,10,0] [0],.corner [1,72057594037927936,7,11,2,12,1,3,5,4,2,0,3,1,1,2,1,0,0] [0],.land 655 3880 1 0,.corner [1,72057594037927936,9,11,6,2,7,12,1,3,4,10,2,1,6,1,1,2,1,2,2,5,1,1,12,1,0,0,0] [0]],[0,1,2,-9,259433999846334,3,-5,7094091029736277,-5,2520215072052469]⟩
def localLedger : Ledger := fun key => if key = (655,3880,1,0) then some [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-20397725950284588),(2520215072052469,7094091029736277),(-21757574346970227,-16318180760227671),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(259433999846334,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3880S1O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,1,5,10,0] [0],.land 655 3880 2 0,.corner [1,72057594037927936,7,11,2,7,1,3,4,10,1,3,0] [0]],[0,1,2,-5,8447368674565582,-5,2959653985837131]⟩
def localLedger : Ledger := fun key => if key = (655,3880,2,0) then some [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(2959653985837131,8447368674565582),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3880S2O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.land 655 3880 3 0,.corner [1,72057594037927936,6,11,0,2,7,1,10,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,11,0,2,7,1,3,10,2,0,3,1,1,0,1,0,0] [0]],[0,1,2,-9,12693590105247646,3,-5,8399883440670528,-5,2301585125981992]⟩
def localLedger : Ledger := fun key => if key = (655,3880,3,0) then some [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(2301585125981992,8399883440670528),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,12693590105247646)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3880S3O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,1,9,10,0] [0],.land 655 3880 4 0,.corner [1,72057594037927936,9,11,0,2,7,1,9,3,4,10,2,2,6,1,1,7,1,0,2,0,4,1,1,4,1,0,0] [0]],[0,1,2,-5,8416680065840769,-5,2499524454500419]⟩
def localLedger : Ledger := fun key => if key = (655,3880,4,0) then some [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(2499524454500419,8416680065840769),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3880S4O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,12,1,10,0] [0],.land 655 3880 5 0],[0,1,-5,329136031135162]⟩
def localLedger : Ledger := fun key => if key = (655,3880,5,0) then some [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(329136031135162,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3880S5O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,8,5,0] [0],.land 655 3880 6 0],[0,1,-5,329113693281010]⟩
def localLedger : Ledger := fun key => if key = (655,3880,6,0) then some [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(329113693281010,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3880S6O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,10,11,0] [0],.land 655 3880 7 0,.corner [1,72057594037927936,7,0,2,7,1,9,10,11,2,1,5,1,1,7,1,0,0] [0]],[0,1,2,-9,11928448704683729,-5,3449529612568640]⟩
def localLedger : Ledger := fun key => if key = (655,3880,7,0) then some [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(3449529612568640,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,11928448704683729)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3880S7O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,0,2,1,9,10,2,1,4,1,1,2,1,0,0] [0],.land 655 3880 8 0,.corner [1,72057594037927936,7,11,0,2,7,1,9,10,0] [0]],[0,1,2,-9,16986276434293186,-5,329113693281010]⟩
def localLedger : Ledger := fun key => if key = (655,3880,8,0) then some [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(329113693281010,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,16986276434293186)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3880S8O0
namespace FifthStrict.CloudRoute.Crop.P655L3890S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-19037877553598949,-17678029156913310),(2152720621883097,2690900777353871),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,6,2,12,1,5,4,2,0,3,1,1,6,1,0,0] [0],.land 655 3890 1 0],[0,1,-9,558636585842201]⟩
def localLedger : Ledger := fun key => if key = (655,3890,1,0) then some [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-19037877553598949,-17678029156913310),(2152720621883097,2690900777353871),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(558636585842201,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3890S1O0
namespace FifthStrict.CloudRoute.Crop.P655L3908S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 3908 0 0,.corner [1,72057594037927936,5,0,2,1,8,5,0] [0]],[0,1,-7,2096022104014354]⟩
def localLedger : Ledger := fun key => if key = (655,3908,0,0) then some [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(0,2096022104014354),(-5439393586742557,0),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3908S0O0
namespace FifthStrict.CloudRoute.Crop.P655L3908S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(198078657056796327,212227132560853208),(-13598483966856393,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [2,47121399305197056,5,0,2,1,3,4,0,24936194732730880,6,1,10,11,0,6,2,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P655L3908S1O0
namespace FifthStrict.CloudRoute.Crop.P655L3908S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.land 655 3908 2 0,.corner [1,72057594037927936,7,11,0,6,2,1,9,10,1,4,0] [0],.corner [1,72057594037927936,5,0,2,1,3,4,0] [0]],[0,1,-9,15784755685387459,2,-5,7256611168481300]⟩
def localLedger : Ledger := fun key => if key = (655,3908,2,0) then some [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,7256611168481300),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(8610882487532388,15784755685387459)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3908S2O0
namespace FifthStrict.CloudRoute.Crop.P655L3908S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.land 655 3908 3 0,.corner [1,72057594037927936,7,0,6,2,1,9,10,11,1,3,0] [0]],[0,1,-9,17214275308740475]⟩
def localLedger : Ledger := fun key => if key = (655,3908,3,0) then some [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(8610882487532388,17214275308740475)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3908S3O0
namespace FifthStrict.CloudRoute.Crop.P655L3908S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 3908 4 0,.corner [1,72057594037927936,5,0,2,1,3,4,0] [0]],[0,1,-5,7863903203545732]⟩
def localLedger : Ledger := fun key => if key = (655,3908,4,0) then some [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,7863903203545732),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L3908S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0655Block0003 : List (Ledger × CropRoute.Packet × Box) := [(P655L3783S15O0.localLedger,P655L3783S15O0.packet,P655L3783S15O0.box),(P655L3880S0O0.localLedger,P655L3880S0O0.packet,P655L3880S0O0.box),(P655L3880S1O0.localLedger,P655L3880S1O0.packet,P655L3880S1O0.box),(P655L3880S2O0.localLedger,P655L3880S2O0.packet,P655L3880S2O0.box),(P655L3880S3O0.localLedger,P655L3880S3O0.packet,P655L3880S3O0.box),(P655L3880S4O0.localLedger,P655L3880S4O0.packet,P655L3880S4O0.box),(P655L3880S5O0.localLedger,P655L3880S5O0.packet,P655L3880S5O0.box),(P655L3880S6O0.localLedger,P655L3880S6O0.packet,P655L3880S6O0.box),(P655L3880S7O0.localLedger,P655L3880S7O0.packet,P655L3880S7O0.box),(P655L3880S8O0.localLedger,P655L3880S8O0.packet,P655L3880S8O0.box),(P655L3890S1O0.localLedger,P655L3890S1O0.packet,P655L3890S1O0.box),(P655L3908S0O0.localLedger,P655L3908S0O0.packet,P655L3908S0O0.box),(P655L3908S1O0.localLedger,P655L3908S1O0.packet,P655L3908S1O0.box),(P655L3908S2O0.localLedger,P655L3908S2O0.packet,P655L3908S2O0.box),(P655L3908S3O0.localLedger,P655L3908S3O0.packet,P655L3908S3O0.box),(P655L3908S4O0.localLedger,P655L3908S4O0.packet,P655L3908S4O0.box)]
private theorem batchOK_Part0655Block0003 : CropRoute.batchPackets batchRows_Part0655Block0003 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P655L3783S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3783S15O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3880S0O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3880S1O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3880S2O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3880S3O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3880S4O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3880S5O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3880S6O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3880S7O0
namespace FifthStrict.CloudRoute.Crop.P655L3880S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3880S8O0
namespace FifthStrict.CloudRoute.Crop.P655L3890S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3890S1O0
namespace FifthStrict.CloudRoute.Crop.P655L3908S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3908S0O0
namespace FifthStrict.CloudRoute.Crop.P655L3908S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3908S1O0
namespace FifthStrict.CloudRoute.Crop.P655L3908S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3908S2O0
namespace FifthStrict.CloudRoute.Crop.P655L3908S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3908S3O0
namespace FifthStrict.CloudRoute.Crop.P655L3908S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0003 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0003 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L3908S4O0
