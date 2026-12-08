import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P398L1794S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,1062535190376704,7,1,4,10,11,0,2,12,2,2,6,1,1,11,1,0,0,4250048803810816,5,0,2,12,1,4,0,65203461391902976,7,12,1,9,4,10,11,2,2,0,3,1,1,1,1,0,0,1541548651837440,6,3,1,4,11,0,2,2,0,2,1,1,1,1,0,0] [4,12,0,9,0,10,0,0,0],.land 398 1794 9 0,.corner [1,72057594037927936,7,2,0,12,1,6,4,7,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,2,0,12,1,4,7,1,2,0] [0]],[0,1,-9,5137113420905329,2,-7,17177654198298519,3,-5,14726535153169018]⟩
def localLedger : Ledger := fun key => if key = (398,1794,9,0) then some [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(12916323731298582,14726535153169018),(-21757574346970227,-16318180760227671),(8610882487532388,17177654198298519),(-5439393586742557,0),(5137113420905329,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L1794S9O0
namespace FifthStrict.CloudRoute.Crop.P398L1794S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,1062535190376704,7,1,4,10,11,0,2,12,2,2,6,1,1,11,1,0,0,4250048803810816,5,0,2,12,1,4,0,65203461391902976,7,12,1,9,4,10,11,2,2,0,3,1,1,1,1,0,0,1541548651837440,6,3,1,4,11,0,2,2,0,2,1,1,1,1,0,0] [4,12,0,9,0,3,10,0,0,0,0],.land 398 1794 11 0],[0,1,-9,3874175102297314]⟩
def localLedger : Ledger := fun key => if key = (398,1794,11,0) then some [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(3874175102297314,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L1794S11O0
namespace FifthStrict.CloudRoute.Crop.P398L1794S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,5,12,1,4,11,2,1,5,1,1,5,1,0,0] [0],.land 398 1794 13 0],[0,1,-7,1084324116234620]⟩
def localLedger : Ledger := fun key => if key = (398,1794,13,0) then some [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1084324116234620,8610882487532388),(-5439393586742557,0),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L1794S13O0
namespace FifthStrict.CloudRoute.Crop.P398L1794S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,1062535190376704,7,1,4,10,11,0,2,12,2,2,6,1,1,11,1,0,0,4250048803810816,5,0,2,12,1,4,0,65203461391902976,7,12,1,9,4,10,11,2,2,0,3,1,1,1,1,0,0,1541548651837440,6,3,1,4,11,0,2,2,0,2,1,1,1,1,0,0] [0],.land 398 1794 14 0,.corner [1,72057594037927936,6,2,12,1,6,4,11,2,1,4,1,1,1,1,0,0] [0]],[0,1,-9,673683740483157,2,-7,17064462526704040]⟩
def localLedger : Ledger := fun key => if key = (398,1794,14,0) then some [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17064462526704040),(-5439393586742557,0),(673683740483157,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L1794S14O0
namespace FifthStrict.CloudRoute.Crop.P398L1794S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,1062535190376704,7,1,4,10,11,0,2,12,2,2,6,1,1,11,1,0,0,4250048803810816,5,0,2,12,1,4,0,65203461391902976,7,12,1,9,4,10,11,2,2,0,3,1,1,1,1,0,0,1541548651837440,6,3,1,4,11,0,2,2,0,2,1,1,1,1,0,0] [4,12,0,9,0,3,10,0,0,0,0],.land 398 1794 15 0,.corner [1,72057594037927936,7,2,0,12,1,6,4,11,2,2,5,1,1,1,1,0,0] [0]],[0,1,-9,3874175102297314,2,-7,14578413562864654]⟩
def localLedger : Ledger := fun key => if key = (398,1794,15,0) then some [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,14578413562864654),(-5439393586742557,0),(3874175102297314,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L1794S15O0
namespace FifthStrict.CloudRoute.Crop.P398L1794S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,1062535190376704,7,1,4,10,11,0,2,12,2,2,6,1,1,11,1,0,0,4250048803810816,5,0,2,12,1,4,0,65203461391902976,7,12,1,9,4,10,11,2,2,0,3,1,1,1,1,0,0,1541548651837440,6,3,1,4,11,0,2,2,0,2,1,1,1,1,0,0] [0],.land 398 1794 16 0,.corner [1,72057594037927936,6,2,12,1,6,4,11,2,1,4,1,1,1,1,0,0] [0]],[0,1,-9,3376510770226246,2,-7,14211606542142403]⟩
def localLedger : Ledger := fun key => if key = (398,1794,16,0) then some [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,14211606542142403),(-5439393586742557,0),(3376510770226246,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L1794S16O0
namespace FifthStrict.CloudRoute.Crop.P398L2382S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,12,1,9,4,10,11,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,11,0,8,5,3,1,4,7,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,11,0,8,5,12,1,4,7,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,11,0,2,5,1,4,10,1,3,0] [0],.corner [1,72057594037927936,5,11,2,3,1,4,0] [0],.corner [1,72057594037927936,8,11,0,2,8,3,1,4,10,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,8,11,0,2,8,5,1,4,10,2,0,4,1,1,0,1,0,0] [0]],[0,1,2,-5,2152720621883097,0,-9,5381801554707742,-3,221954209469892313,3,-6,-19037877553598949,4,0,5,6,-5,2152720621883097,0,-9,5381801554707742,-3,221954209469892313,-6,-19037877553598949,-2,123799160660497704]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P398L2382S0O0
namespace FifthStrict.CloudRoute.Crop.P398L2382S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,5,1,4,7,0] [0],.corner [1,72057594037927936,6,2,5,1,4,10,11,0] [0],.corner [1,72057594037927936,6,2,5,1,4,7,11,1,1,0] [6,0,0],.corner [1,72057594037927936,7,12,1,9,4,10,11,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,2,8,3,5,1,4,10,11,2,1,5,1,1,3,1,0,0] [0],.corner [1,72057594037927936,7,2,8,5,1,4,10,11,1,4,0] [0]],[0,1,-6,-19037877553598949,2,3,4,5,-5,2152720621883097,3,-9,5381801554707742,-3,221954209469892313,-6,-19037877553598949,-2,123799160660497704]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P398L2382S1O0
namespace FifthStrict.CloudRoute.Crop.P398L2382S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,5,1,4,10,11,2,0,4,1,1,8,1,0,0] [0],.land 398 2382 3 0],[0,1,-7,610891311886626,0,-5,3080084563328661]⟩
def localLedger : Ledger := fun key => if key = (398,2382,3,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(0,3080084563328661),(-16318180760227671,-10878787173485114),(610891311886626,4305441243766194),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P398L2382S3O0
namespace FifthStrict.CloudRoute.Crop.P398L2382S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 398 2382 4 0,.corner [1,72057594037927936,8,2,8,5,12,1,4,10,11,2,2,6,1,1,12,1,0,0] [0]],[0,1,-5,8581467857070166]⟩
def localLedger : Ledger := fun key => if key = (398,2382,4,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(4305441243766194,8581467857070166),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P398L2382S4O0
namespace FifthStrict.CloudRoute.Crop.P398L2384S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-21757574346970227,-19037877553598949),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-3399620991714099,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 398 2384 0 0,.corner [1,72057594037927936,8,2,3,12,1,6,4,7,11,1,4,0] [0]],[0,1,-7,12734048282572121]⟩
def localLedger : Ledger := fun key => if key = (398,2384,0,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-21757574346970227,-19037877553598949),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,12734048282572121),(-3399620991714099,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P398L2384S0O0
namespace FifthStrict.CloudRoute.Crop.P398L2408S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 398 2408 13 0,.corner [1,72057594037927936,5,0,1,4,7,11,0] [0]],[0,1,-5,12547115030967048]⟩
def localLedger : Ledger := fun key => if key = (398,2408,13,0) then some [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,12547115030967048),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L2408S13O0
namespace FifthStrict.CloudRoute.Crop.P398L2408S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 398 2408 14 0,.corner [1,72057594037927936,5,0,1,4,7,11,0] [0]],[0,1,-5,11419759560724858]⟩
def localLedger : Ledger := fun key => if key = (398,2408,14,0) then some [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,11419759560724858),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L2408S14O0
namespace FifthStrict.CloudRoute.Crop.P398L2408S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 398 2408 15 0,.corner [1,72057594037927936,8,0,5,12,1,4,7,10,11,2,1,5,1,1,12,1,0,0] [0],.corner [1,72057594037927936,5,0,12,1,4,11,0] [0],.corner [1,72057594037927936,7,12,1,9,4,10,11,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,12,1,4,10,0] [0]],[0,1,2,3,-1,2358079250676146,1,-4,-13598483966856393,-2,116724922908469264,2,3,-1,2358079250676146,4,-4,-13598483966856393,2,3,-1,2358079250676146,4,-4,-13598483966856393,-2,123799160660497704,-2,120262041784483484,-5,12609318028444349]⟩
def localLedger : Ledger := fun key => if key = (398,2408,15,0) then some [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,12609318028444349),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L2408S15O0
namespace FifthStrict.CloudRoute.Crop.P398L2408S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 398 2408 16 0,.corner [1,72057594037927936,7,0,12,1,6,4,7,11,2,0,3,1,1,12,1,0,0] [0]],[0,1,-5,12609318028444349]⟩
def localLedger : Ledger := fun key => if key = (398,2408,16,0) then some [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,12609318028444349),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P398L2408S16O0
namespace FifthStrict.CloudRoute.Crop.P398L2588S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,53523724747668480,7,9,4,10,11,2,12,1,2,0,5,1,1,4,1,2,2,5,1,1,11,1,0,0,0,552771583199488,7,9,4,11,0,2,3,1,2,1,5,1,1,11,1,0,0,8293563487562752,7,9,4,10,0,2,12,1,2,0,5,1,1,4,1,2,2,5,1,1,0,1,0,0,0,9687534219497216,6,4,0,2,12,1,9,2,3,5,1,1,1,1,0,0] [0],.land 398 2588 0 0,.corner [1,72057594037927936,5,0,5,1,4,7,0] [0]],[0,0,1,0,-9,7218835695382857,0,-8,-1732585937541196,-8,-4791080604544214,0,-7,11702945184717974,-6,-17278306407378518,0,-5,13402195117529404,2,-4,-14772178594960462]⟩
def localLedger : Ledger := fun key => if key = (398,2588,0,0) then some [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(224607048626902978,226375608064910089),(-16318180760227671,-14772178594960462),(12916323731298582,13402195117529404),(-17278306407378518,-16318180760227671),(8610882487532388,11702945184717974),(-4791080604544214,-1732585937541196),(4305441243766194,7218835695382857)] else (none)
end FifthStrict.CloudRoute.Crop.P398L2588S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0398Block0003 : List (Ledger × CropRoute.Packet × Box) := [(P398L1794S9O0.localLedger,P398L1794S9O0.packet,P398L1794S9O0.box),(P398L1794S11O0.localLedger,P398L1794S11O0.packet,P398L1794S11O0.box),(P398L1794S13O0.localLedger,P398L1794S13O0.packet,P398L1794S13O0.box),(P398L1794S14O0.localLedger,P398L1794S14O0.packet,P398L1794S14O0.box),(P398L1794S15O0.localLedger,P398L1794S15O0.packet,P398L1794S15O0.box),(P398L1794S16O0.localLedger,P398L1794S16O0.packet,P398L1794S16O0.box),(P398L2382S0O0.localLedger,P398L2382S0O0.packet,P398L2382S0O0.box),(P398L2382S1O0.localLedger,P398L2382S1O0.packet,P398L2382S1O0.box),(P398L2382S3O0.localLedger,P398L2382S3O0.packet,P398L2382S3O0.box),(P398L2382S4O0.localLedger,P398L2382S4O0.packet,P398L2382S4O0.box),(P398L2384S0O0.localLedger,P398L2384S0O0.packet,P398L2384S0O0.box),(P398L2408S13O0.localLedger,P398L2408S13O0.packet,P398L2408S13O0.box),(P398L2408S14O0.localLedger,P398L2408S14O0.packet,P398L2408S14O0.box),(P398L2408S15O0.localLedger,P398L2408S15O0.packet,P398L2408S15O0.box),(P398L2408S16O0.localLedger,P398L2408S16O0.packet,P398L2408S16O0.box),(P398L2588S0O0.localLedger,P398L2588S0O0.packet,P398L2588S0O0.box)]
private theorem batchOK_Part0398Block0003 : CropRoute.batchPackets batchRows_Part0398Block0003 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P398L1794S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L1794S9O0
namespace FifthStrict.CloudRoute.Crop.P398L1794S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L1794S11O0
namespace FifthStrict.CloudRoute.Crop.P398L1794S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L1794S13O0
namespace FifthStrict.CloudRoute.Crop.P398L1794S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L1794S14O0
namespace FifthStrict.CloudRoute.Crop.P398L1794S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L1794S15O0
namespace FifthStrict.CloudRoute.Crop.P398L1794S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L1794S16O0
namespace FifthStrict.CloudRoute.Crop.P398L2382S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2382S0O0
namespace FifthStrict.CloudRoute.Crop.P398L2382S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2382S1O0
namespace FifthStrict.CloudRoute.Crop.P398L2382S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2382S3O0
namespace FifthStrict.CloudRoute.Crop.P398L2382S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2382S4O0
namespace FifthStrict.CloudRoute.Crop.P398L2384S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2384S0O0
namespace FifthStrict.CloudRoute.Crop.P398L2408S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2408S13O0
namespace FifthStrict.CloudRoute.Crop.P398L2408S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2408S14O0
namespace FifthStrict.CloudRoute.Crop.P398L2408S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2408S15O0
namespace FifthStrict.CloudRoute.Crop.P398L2408S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2408S16O0
namespace FifthStrict.CloudRoute.Crop.P398L2588S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0398Block0003 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0398Block0003 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P398L2588S0O0
