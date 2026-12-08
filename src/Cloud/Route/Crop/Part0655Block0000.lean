import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P655L1118S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 1118 0 0,.corner [1,72057594037927936,6,11,2,3,1,9,5,0] [0],.corner [1,72057594037927936,6,11,2,12,1,9,4,2,1,4,1,1,12,1,0,0] [0],.corner [1,72057594037927936,5,11,2,3,1,5,0] [0]],[0,1,2,-5,6458161865649291,3,2,-5,6458161865649291,-2,314803579965265592,-7,12497038605990390]⟩
def localLedger : Ledger := fun key => if key = (655,1118,0,0) then some [(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12497038605990390),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1118S0O0
namespace FifthStrict.CloudRoute.Crop.P655L1118S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,2,7,1,9,4,5,1,2,0] [0],.land 655 1118 1 0],[0,1,-7,8949940128790633]⟩
def localLedger : Ledger := fun key => if key = (655,1118,1,0) then some [(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(8949940128790633,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1118S1O0
namespace FifthStrict.CloudRoute.Crop.P655L1118S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,3,1,8,5,2,0,3,1,1,2,1,0,0] [0],.land 655 1118 3 0,.corner [1,72057594037927936,6,11,2,12,1,9,4,2,1,4,1,1,12,1,0,0] [0]],[0,1,2,-7,14069269014911463,-5,5371822298509430]⟩
def localLedger : Ledger := fun key => if key = (655,1118,3,0) then some [(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(5371822298509430,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,14069269014911463),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1118S3O0
namespace FifthStrict.CloudRoute.Crop.P655L1118S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,3,1,8,5,2,0,3,1,1,2,1,0,0] [0],.land 655 1118 4 0,.corner [1,72057594037927936,6,11,2,12,1,9,4,2,1,4,1,1,12,1,0,0] [0]],[0,1,2,-7,15132953674485799,-5,5033815977548198]⟩
def localLedger : Ledger := fun key => if key = (655,1118,4,0) then some [(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(5033815977548198,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15132953674485799),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1118S4O0
namespace FifthStrict.CloudRoute.Crop.P655L1118S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,12,1,9,4,2,1,4,1,1,12,1,0,0] [0],.corner [1,72057594037927936,4,11,2,1,5,0] [2,0,6,9,0,10,4,8,0,1,0,0,0,0,0],.corner [1,72057594037927936,5,11,2,1,5,10,0] [2,0,6,9,0,10,0,0,0],.corner [1,72057594037927936,6,11,2,3,1,8,5,0] [0],.corner [1,72057594037927936,6,11,2,1,8,5,10,1,2,0] [0]],[0,0,1,2,-6,-13598483966856393,-3,224607048626902978,0,-1,7074237752028440,0,0,3,0,-5,6458161865649291,-4,-20397725950284588,0,-1,5895198126690366,4,-6,-13598483966856393,-3,224607048626902978,0,-1,7074237752028440,-2,314803579965265592,-3,222838489188895868]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P655L1118S5O0
namespace FifthStrict.CloudRoute.Crop.P655L1581S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,3,12,1,5,6,11,2,1,4,1,1,12,1,0,0] [0],.land 655 1581 2 0,.corner [1,72057594037927936,6,12,1,9,4,11,2,2,0,3,1,1,1,1,0,0] [0]],[0,1,2,-7,9501580642827693,-5,612205642401878]⟩
def localLedger : Ledger := fun key => if key = (655,1581,2,0) then some [(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(612205642401878,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,9501580642827693),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1581S2O0
namespace FifthStrict.CloudRoute.Crop.P655L1581S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 655 1581 3 0,.corner [1,72057594037927936,6,2,12,1,8,5,11,2,0,3,1,1,12,1,0,0] [0]],[0,1,-7,11024561127375723]⟩
def localLedger : Ledger := fun key => if key = (655,1581,3,0) then some [(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,11024561127375723),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1581S3O0
namespace FifthStrict.CloudRoute.Crop.P655L1581S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,12,1,5,11,0] [6,0,0],.corner [1,72057594037927936,6,12,1,9,4,11,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,2,3,12,1,5,11,2,1,4,1,1,12,1,0,0] [0],.corner [1,72057594037927936,7,2,3,12,1,5,4,11,2,1,4,1,1,12,1,0,0] [0]],[0,1,2,1,-5,2152720621883097,-3,224607048626902978,1,-1,7074237752028440,3,1,-1,7074237752028440,-6,-13598483966856393,-2,314803579965265592]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P655L1581S4O0
namespace FifthStrict.CloudRoute.Crop.P655L1581S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 655 1581 5 0,.corner [1,72057594037927936,6,2,12,1,8,5,11,1,3,0] [0]],[0,1,-7,11456566579759431]⟩
def localLedger : Ledger := fun key => if key = (655,1581,5,0) then some [(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,11456566579759431),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1581S5O0
namespace FifthStrict.CloudRoute.Crop.P655L1581S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 655 1581 6 0,.corner [1,72057594037927936,5,2,12,1,8,5,0] [0]],[0,1,-7,11757260757951883]⟩
def localLedger : Ledger := fun key => if key = (655,1581,6,0) then some [(4716158501352293,9432317002704587),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,11757260757951883),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1581S6O0
namespace FifthStrict.CloudRoute.Crop.P655L1615S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,7534522176590839)]
def packet : CropRoute.Packet := ⟨#[.land 655 1615 0 0,.corner [1,72057594037927936,6,2,12,1,9,8,5,2,0,3,1,1,12,1,0,0] [0]],[0,1,-7,15595177920081194]⟩
def localLedger : Ledger := fun key => if key = (655,1615,0,0) then some [(0,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15595177920081194),(-5439393586742557,-2719696793371279),(6458161865649291,7534522176590839)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1615S0O0
namespace FifthStrict.CloudRoute.Crop.P655L1615S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,7534522176590839)]
def packet : CropRoute.Packet := ⟨#[.land 655 1615 1 0,.corner [1,72057594037927936,6,2,12,1,9,5,6,2,0,3,1,1,12,1,0,0] [0]],[0,1,-7,15392172942701901]⟩
def localLedger : Ledger := fun key => if key = (655,1615,1,0) then some [(0,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,15392172942701901),(-5439393586742557,-2719696793371279),(6458161865649291,7534522176590839)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1615S1O0
namespace FifthStrict.CloudRoute.Crop.P655L1615S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 1615 2 0,.corner [1,72057594037927936,7,2,3,1,9,8,5,11,2,0,4,1,1,3,1,0,0] [0]],[0,1,-7,15671313253365728]⟩
def localLedger : Ledger := fun key => if key = (655,1615,2,0) then some [(0,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15671313253365728),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1615S2O0
namespace FifthStrict.CloudRoute.Crop.P655L1764S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-22097536446141637,-21757574346970227),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-2039772595028460),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 1764 0 0,.corner [1,72057594037927936,7,2,12,1,9,8,5,4,2,0,3,1,1,12,1,0,0] [0]],[0,1,-7,16743520164586930]⟩
def localLedger : Ledger := fun key => if key = (655,1764,0,0) then some [(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-22097536446141637,-21757574346970227),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,16743520164586930),(-2719696793371279,-2039772595028460),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1764S0O0
namespace FifthStrict.CloudRoute.Crop.P655L1872S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,3,12,1,8,5,6,2,0,4,1,1,3,1,0,0] [0],.land 655 1872 0 0,.corner [1,72057594037927936,6,2,12,1,8,5,6,2,0,3,1,1,12,1,0,0] [0]],[0,1,2,-7,11002719750046886,-5,968562870836748]⟩
def localLedger : Ledger := fun key => if key = (655,1872,0,0) then some [(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(968562870836748,4305441243766194),(-24477271140341506,-21757574346970227),(8610882487532388,11002719750046886),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1872S0O0
namespace FifthStrict.CloudRoute.Crop.P655L1872S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(325414936593308252,332489174345336692),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.land 655 1872 1 0,.corner [1,72057594037927936,6,2,3,1,8,5,6,1,3,0] [0]],[0,1,-7,12498382480119197]⟩
def localLedger : Ledger := fun key => if key = (655,1872,1,0) then some [(4716158501352293,9432317002704587),(325414936593308252,332489174345336692),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-27196967933712784,-21757574346970227),(8610882487532388,12498382480119197),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)] else (none)
end FifthStrict.CloudRoute.Crop.P655L1872S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0655Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P655L1118S0O0.localLedger,P655L1118S0O0.packet,P655L1118S0O0.box),(P655L1118S1O0.localLedger,P655L1118S1O0.packet,P655L1118S1O0.box),(P655L1118S3O0.localLedger,P655L1118S3O0.packet,P655L1118S3O0.box),(P655L1118S4O0.localLedger,P655L1118S4O0.packet,P655L1118S4O0.box),(P655L1118S5O0.localLedger,P655L1118S5O0.packet,P655L1118S5O0.box),(P655L1581S2O0.localLedger,P655L1581S2O0.packet,P655L1581S2O0.box),(P655L1581S3O0.localLedger,P655L1581S3O0.packet,P655L1581S3O0.box),(P655L1581S4O0.localLedger,P655L1581S4O0.packet,P655L1581S4O0.box),(P655L1581S5O0.localLedger,P655L1581S5O0.packet,P655L1581S5O0.box),(P655L1581S6O0.localLedger,P655L1581S6O0.packet,P655L1581S6O0.box),(P655L1615S0O0.localLedger,P655L1615S0O0.packet,P655L1615S0O0.box),(P655L1615S1O0.localLedger,P655L1615S1O0.packet,P655L1615S1O0.box),(P655L1615S2O0.localLedger,P655L1615S2O0.packet,P655L1615S2O0.box),(P655L1764S0O0.localLedger,P655L1764S0O0.packet,P655L1764S0O0.box),(P655L1872S0O0.localLedger,P655L1872S0O0.packet,P655L1872S0O0.box),(P655L1872S1O0.localLedger,P655L1872S1O0.packet,P655L1872S1O0.box)]
private theorem batchOK_Part0655Block0000 : CropRoute.batchPackets batchRows_Part0655Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P655L1118S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1118S0O0
namespace FifthStrict.CloudRoute.Crop.P655L1118S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1118S1O0
namespace FifthStrict.CloudRoute.Crop.P655L1118S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1118S3O0
namespace FifthStrict.CloudRoute.Crop.P655L1118S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1118S4O0
namespace FifthStrict.CloudRoute.Crop.P655L1118S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1118S5O0
namespace FifthStrict.CloudRoute.Crop.P655L1581S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1581S2O0
namespace FifthStrict.CloudRoute.Crop.P655L1581S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1581S3O0
namespace FifthStrict.CloudRoute.Crop.P655L1581S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1581S4O0
namespace FifthStrict.CloudRoute.Crop.P655L1581S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1581S5O0
namespace FifthStrict.CloudRoute.Crop.P655L1581S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1581S6O0
namespace FifthStrict.CloudRoute.Crop.P655L1615S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1615S0O0
namespace FifthStrict.CloudRoute.Crop.P655L1615S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1615S1O0
namespace FifthStrict.CloudRoute.Crop.P655L1615S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1615S2O0
namespace FifthStrict.CloudRoute.Crop.P655L1764S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1764S0O0
namespace FifthStrict.CloudRoute.Crop.P655L1872S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1872S0O0
namespace FifthStrict.CloudRoute.Crop.P655L1872S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0655Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0655Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P655L1872S1O0
