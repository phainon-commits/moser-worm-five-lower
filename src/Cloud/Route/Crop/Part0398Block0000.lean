import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P398L200S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-24477271140341506,-21757574346970227),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,5,1,9,4,10,11,1,1,0] [0],.land 398 200 0 0,.corner [1,72057594037927936,7,2,5,1,9,4,10,11,0] [0]],[0,1,2,-9,8525505047236550,-7,6045197632490105]⟩
def localLedger : Ledger := fun key => if key = (398,200,0,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-24477271140341506,-21757574346970227),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(6045197632490105,8610882487532388),(-6119317785085377,-5439393586742557),(4305441243766194,8525505047236550)] else (none)
end FifthStrict.CloudRoute.Crop.P398L200S0O0
namespace FifthStrict.CloudRoute.Crop.P398L417S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485)]
def packet : CropRoute.Packet := ⟨#[.land 398 417 0 0,.corner [2,55677788669774336,4,2,1,4,11,0,16379805368153600,5,2,12,1,4,11,0] [0]],[0,1,-5,11368454553769853]⟩
def localLedger : Ledger := fun key => if key = (398,417,0,0) then some [(0,2358079250676146),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,11368454553769853),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485)] else (none)
end FifthStrict.CloudRoute.Crop.P398L417S0O0
namespace FifthStrict.CloudRoute.Crop.P398L417S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485)]
def packet : CropRoute.Packet := ⟨#[.land 398 417 1 0,.corner [1,72057594037927936,4,2,1,4,11,0] [0],.corner [1,72057594037927936,7,2,8,5,1,4,7,11,1,1,0] [0],.corner [1,72057594037927936,5,2,0,1,4,7,0] [0],.corner [1,72057594037927936,5,2,8,1,4,7,0] [0]],[0,1,2,3,-7,10763603109415485,-3,215764251436867428,4,-2,123799160660497704,-5,11368454553769853]⟩
def localLedger : Ledger := fun key => if key = (398,417,1,0) then some [(0,2358079250676146),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,11368454553769853),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485)] else (none)
end FifthStrict.CloudRoute.Crop.P398L417S1O0
namespace FifthStrict.CloudRoute.Crop.P398L417S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.land 398 417 2 0,.corner [1,72057594037927936,6,2,1,6,4,7,11,2,2,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,7,2,0,1,6,4,7,11,2,0,3,1,1,0,1,0,0] [0]],[0,1,-7,15573735741823327,2,-5,11575764251816972]⟩
def localLedger : Ledger := fun key => if key = (398,417,2,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,11575764251816972),(-21757574346970227,-16318180760227671),(12916323731298582,15573735741823327),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)] else (none)
end FifthStrict.CloudRoute.Crop.P398L417S2O0
namespace FifthStrict.CloudRoute.Crop.P398L618S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [3,14274756186595584,6,4,11,2,3,12,1,0,40037812554046976,6,11,2,12,1,9,4,2,1,4,1,1,12,1,0,0,17745025297285376,5,2,3,1,4,11,0] [0],.land 398 618 7 0],[0,1,-5,4367345922804178]⟩
def localLedger : Ledger := fun key => if key = (398,618,7,0) then some [(0,4716158501352293),(127336279536511924,134410517288540364),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4367345922804178,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L618S7O0
namespace FifthStrict.CloudRoute.Crop.P398L618S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [3,14274756186595584,6,4,11,2,3,12,1,0,40037812554046976,6,11,2,12,1,9,4,2,1,4,1,1,12,1,0,0,17745025297285376,5,2,3,1,4,11,0] [0],.corner [1,72057594037927936,8,11,2,8,12,1,6,4,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,11,2,12,1,6,4,7,10,1,2,0] [0],.land 398 618 8 0,.corner [1,72057594037927936,8,11,2,12,1,6,4,7,10,1,4,0] [0],.corner [1,72057594037927936,8,11,2,8,12,1,6,4,10,1,5,0] [0]],[0,1,2,3,-9,5298996570519057,4,-7,12877835608595105,-7,10455690201452313,5,-6,-11394375832073116,-5,6484630781667243]⟩
def localLedger : Ledger := fun key => if key = (398,618,8,0) then some [(0,4716158501352293),(134410517288540364,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(6484630781667243,8610882487532388),(-16318180760227671,-11394375832073116),(10455690201452313,12877835608595105),(-8159090380113836,-5439393586742557),(5298996570519057,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L618S8O0
namespace FifthStrict.CloudRoute.Crop.P398L669S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,2,5,1,9,4,10,1,1,0] [0],.land 398 669 0 0,.corner [1,72057594037927936,6,11,2,12,1,9,4,2,1,4,1,1,12,1,0,0] [0]],[0,1,-7,5214590466590850,2,-5,7080495202893201]⟩
def localLedger : Ledger := fun key => if key = (398,669,0,0) then some [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,7080495202893201),(-19037877553598949,-16318180760227671),(5214590466590850,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L669S0O0
namespace FifthStrict.CloudRoute.Crop.P398L669S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,8,1,4,10,1,3,0] [0],.land 398 669 3 0,.corner [1,72057594037927936,6,11,2,12,1,9,4,2,1,4,1,1,12,1,0,0] [0]],[0,1,-7,4667344745214164,2,-5,7426211686416490]⟩
def localLedger : Ledger := fun key => if key = (398,669,3,0) then some [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,7426211686416490),(-21757574346970227,-16318180760227671),(4667344745214164,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L669S3O0
namespace FifthStrict.CloudRoute.Crop.P398L669S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 398 669 4 0,.corner [1,72057594037927936,6,11,2,12,1,9,4,2,1,4,1,1,12,1,0,0] [0]],[0,1,-5,8599114761850055]⟩
def localLedger : Ledger := fun key => if key = (398,669,4,0) then some [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8599114761850055),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L669S4O0
namespace FifthStrict.CloudRoute.Crop.P398L669S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,2,3,1,6,4,7,10,2,0,4,1,1,2,1,0,0] [0],.land 398 669 8 0],[0,1,-5,4794978199805724]⟩
def localLedger : Ledger := fun key => if key = (398,669,8,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4794978199805724,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L669S8O0
namespace FifthStrict.CloudRoute.Crop.P398L669S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,2,3,1,6,4,7,2,0,3,1,1,2,1,0,0] [0],.land 398 669 10 0],[0,1,-5,4473163940800755]⟩
def localLedger : Ledger := fun key => if key = (398,669,10,0) then some [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4473163940800755,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L669S10O0
namespace FifthStrict.CloudRoute.Crop.P398L669S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,1,6,4,10,1,1,0] [0],.land 398 669 11 0,.corner [1,72057594037927936,6,11,2,12,1,9,4,2,1,4,1,1,12,1,0,0] [0]],[0,1,2,-7,12662140568329792,-5,5529701928198410]⟩
def localLedger : Ledger := fun key => if key = (398,669,11,0) then some [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(5529701928198410,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12662140568329792),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L669S11O0
namespace FifthStrict.CloudRoute.Crop.P398L669S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,12,1,9,4,2,1,4,1,1,12,1,0,0] [0],.corner [1,72057594037927936,7,11,2,1,6,4,7,10,1,2,0] [6,2,0,9,0,10,0,0,0],.corner [1,72057594037927936,6,11,2,1,6,4,10,1,1,0] [0]],[0,0,1,2,-6,-13598483966856393,-3,224607048626902978,0,-1,7074237752028440,-3,222838489188895868,0,0,1,2,-6,-13598483966856393,-3,224607048626902978,0,-1,7074237752028440,-3,222838489188895868,-2,137947636164554584]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P398L669S12O0
namespace FifthStrict.CloudRoute.Crop.P398L716S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,2,8,5,1,4,7,10,2,0,4,1,1,2,1,0,0] [0],.land 398 716 0 0],[0,1,-7,9612846214933537]⟩
def localLedger : Ledger := fun key => if key = (398,716,0,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(9612846214933537,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P398L716S0O0
namespace FifthStrict.CloudRoute.Crop.P398L716S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 398 716 1 0,.corner [3,8509868954401280,5,11,2,12,1,4,0,57093898343419136,8,10,11,2,0,12,1,9,4,2,0,4,1,1,11,1,0,0,6453826740107520,5,11,2,1,4,10,0] [0]],[0,1,-5,11964953802399284]⟩
def localLedger : Ledger := fun key => if key = (398,716,1,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(10763603109415485,11964953802399284),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P398L716S1O0
namespace FifthStrict.CloudRoute.Crop.P398L732S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(223722768907899423,224607048626902978),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,12,1,4,7,11,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,2,8,12,1,4,7,11,2,0,4,1,1,8,1,0,0] [0],.land 398 732 0 0],[0,1,2,-9,4554761960289305,-7,8636407449068443,0,-5,10293484233817296]⟩
def localLedger : Ledger := fun key => if key = (398,732,0,0) then some [(0,1179039625338073),(123799160660497704,127336279536511924),(223722768907899423,224607048626902978),(-21757574346970227,-20397725950284588),(8610882487532388,10293484233817296),(-19037877553598949,-16318180760227671),(8636407449068443,10763603109415485),(-6799241983428197,-5439393586742557),(4554761960289305,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P398L732S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0398Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P398L200S0O0.localLedger,P398L200S0O0.packet,P398L200S0O0.box),(P398L417S0O0.localLedger,P398L417S0O0.packet,P398L417S0O0.box),(P398L417S1O0.localLedger,P398L417S1O0.packet,P398L417S1O0.box),(P398L417S2O0.localLedger,P398L417S2O0.packet,P398L417S2O0.box),(P398L618S7O0.localLedger,P398L618S7O0.packet,P398L618S7O0.box),(P398L618S8O0.localLedger,P398L618S8O0.packet,P398L618S8O0.box),(P398L669S0O0.localLedger,P398L669S0O0.packet,P398L669S0O0.box),(P398L669S3O0.localLedger,P398L669S3O0.packet,P398L669S3O0.box),(P398L669S4O0.localLedger,P398L669S4O0.packet,P398L669S4O0.box),(P398L669S8O0.localLedger,P398L669S8O0.packet,P398L669S8O0.box),(P398L669S10O0.localLedger,P398L669S10O0.packet,P398L669S10O0.box),(P398L669S11O0.localLedger,P398L669S11O0.packet,P398L669S11O0.box),(P398L669S12O0.localLedger,P398L669S12O0.packet,P398L669S12O0.box),(P398L716S0O0.localLedger,P398L716S0O0.packet,P398L716S0O0.box),(P398L716S1O0.localLedger,P398L716S1O0.packet,P398L716S1O0.box),(P398L732S0O0.localLedger,P398L732S0O0.packet,P398L732S0O0.box)]
private theorem batchOK_Part0398Block0000 : CropRoute.batchPackets batchRows_Part0398Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P398L200S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L200S0O0
namespace FifthStrict.CloudRoute.Crop.P398L417S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L417S0O0
namespace FifthStrict.CloudRoute.Crop.P398L417S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L417S1O0
namespace FifthStrict.CloudRoute.Crop.P398L417S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L417S2O0
namespace FifthStrict.CloudRoute.Crop.P398L618S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L618S7O0
namespace FifthStrict.CloudRoute.Crop.P398L618S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L618S8O0
namespace FifthStrict.CloudRoute.Crop.P398L669S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L669S0O0
namespace FifthStrict.CloudRoute.Crop.P398L669S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L669S3O0
namespace FifthStrict.CloudRoute.Crop.P398L669S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L669S4O0
namespace FifthStrict.CloudRoute.Crop.P398L669S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L669S8O0
namespace FifthStrict.CloudRoute.Crop.P398L669S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L669S10O0
namespace FifthStrict.CloudRoute.Crop.P398L669S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L669S11O0
namespace FifthStrict.CloudRoute.Crop.P398L669S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L669S12O0
namespace FifthStrict.CloudRoute.Crop.P398L716S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L716S0O0
namespace FifthStrict.CloudRoute.Crop.P398L716S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L716S1O0
namespace FifthStrict.CloudRoute.Crop.P398L732S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L732S0O0
