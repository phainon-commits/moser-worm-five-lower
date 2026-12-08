import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L6061S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 6061 1 0,.corner [1,72057594037927936,5,9,0,1,4,12,0] [0]],[0,1,-5,10888545933445670]⟩
def localLedger : Ledger := fun key => if key = (270,6061,1,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10888545933445670),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L6061S1O0
namespace FifthStrict.CloudRoute.Crop.P270L6061S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 6061 2 0,.corner [1,72057594037927936,8,9,0,8,5,1,6,4,12,1,7,0] [0]],[0,1,-5,10888545933445670]⟩
def localLedger : Ledger := fun key => if key = (270,6061,2,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10888545933445670),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L6061S2O0
namespace FifthStrict.CloudRoute.Crop.P270L6492S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8839014578456656,-8159090380113836),(4305441243766194,5381801554707742)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,8,5,1,4,7,12,2,0,4,1,1,2,1,0,0] [0],.land 270 6492 0 0,.corner [1,72057594037927936,7,9,0,5,1,4,7,12,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,9280508664895270,2,-5,11967559404999695]⟩
def localLedger : Ledger := fun key => if key = (270,6492,0,0) then some [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(10763603109415485,11967559404999695),(-19037877553598949,-16318180760227671),(9280508664895270,12916323731298582),(-8839014578456656,-8159090380113836),(4305441243766194,5381801554707742)] else (none)
end FifthStrict.CloudRoute.Crop.P270L6492S0O0
namespace FifthStrict.CloudRoute.Crop.P270L6492S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 6492 1 0,.corner [1,72057594037927936,5,9,2,0,1,4,0] [0]],[0,1,-5,12149208673233968]⟩
def localLedger : Ledger := fun key => if key = (270,6492,1,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(8610882487532388,12149208673233968),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L6492S1O0
namespace FifthStrict.CloudRoute.Crop.P270L6492S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 6492 2 0,.corner [1,72057594037927936,5,9,2,0,1,4,0] [0]],[0,1,-5,12149208673233968]⟩
def localLedger : Ledger := fun key => if key = (270,6492,2,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(8610882487532388,12149208673233968),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L6492S2O0
namespace FifthStrict.CloudRoute.Crop.P270L6501S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8839014578456656,-8159090380113836),(4305441243766194,5381801554707742)]
def packet : CropRoute.Packet := ⟨#[.land 270 6501 0 0,.corner [1,72057594037927936,8,9,8,5,1,11,4,7,12,1,1,0] [0],.corner [1,72057594037927936,5,9,0,1,4,7,0] [0],.corner [1,72057594037927936,7,9,8,1,11,4,7,12,2,1,4,1,1,1,1,0,0] [0]],[0,1,2,-7,10763603109415485,3,-2,123799160660497704,-5,12075167333632175]⟩
def localLedger : Ledger := fun key => if key = (270,6501,0,0) then some [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,12075167333632175),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8839014578456656,-8159090380113836),(4305441243766194,5381801554707742)] else (none)
end FifthStrict.CloudRoute.Crop.P270L6501S0O0
namespace FifthStrict.CloudRoute.Crop.P270L6501S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 6501 1 0,.corner [1,72057594037927936,5,9,0,1,11,4,0] [0]],[0,1,-5,12240474660114586]⟩
def localLedger : Ledger := fun key => if key = (270,6501,1,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,12240474660114586),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L6501S1O0
namespace FifthStrict.CloudRoute.Crop.P270L6633S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)]
def packet : CropRoute.Packet := ⟨#[.land 270 6633 0 0,.corner [2,48773337597519872,6,0,1,11,4,12,9,0,23284256440408064,5,9,0,1,11,4,0] [0]],[0,1,-5,13302244749415335]⟩
def localLedger : Ledger := fun key => if key = (270,6633,0,0) then some [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13302244749415335),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)] else (none)
end FifthStrict.CloudRoute.Crop.P270L6633S0O0
namespace FifthStrict.CloudRoute.Crop.P270L6633S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,0,8,5,1,11,4,12,2,0,4,1,1,0,1,0,0] [0],.land 270 6633 1 0,.corner [2,48773337597519872,6,0,1,11,4,12,9,0,23284256440408064,5,9,0,1,11,4,0] [0]],[0,1,-7,9406378149584782,2,-5,13310932012952547]⟩
def localLedger : Ledger := fun key => if key = (270,6633,1,0) then some [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13310932012952547),(-13598483966856393,-10878787173485114),(9406378149584782,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L6633S1O0
namespace FifthStrict.CloudRoute.Crop.P270L6633S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,0,8,5,1,11,4,12,2,0,4,1,1,0,1,0,0] [0],.land 270 6633 2 0,.corner [2,48773337597519872,6,0,1,11,4,12,9,0,23284256440408064,5,9,0,1,11,4,0] [0]],[0,1,-7,9338771553130577,2,-5,13310932012952547]⟩
def localLedger : Ledger := fun key => if key = (270,6633,2,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13310932012952547),(-16318180760227671,-13598483966856393),(9338771553130577,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L6633S2O0
namespace FifthStrict.CloudRoute.Crop.P270L6633S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,0,8,5,1,11,4,12,2,0,4,1,1,0,1,0,0] [0],.land 270 6633 3 0,.corner [2,48773337597519872,6,0,1,11,4,12,9,0,23284256440408064,5,9,0,1,11,4,0] [0]],[0,1,-7,9259837502893609,2,-5,13310932012952547]⟩
def localLedger : Ledger := fun key => if key = (270,6633,3,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13310932012952547),(-13598483966856393,-10878787173485114),(9259837502893609,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L6633S3O0
namespace FifthStrict.CloudRoute.Crop.P270L7606S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,0,8,5,1,11,4,12,1,7,0] [0],.land 270 7606 0 0,.corner [1,72057594037927936,7,9,0,5,1,11,4,12,1,6,0] [0]],[0,1,-7,9819591702019339,2,-5,12359556319445725]⟩
def localLedger : Ledger := fun key => if key = (270,7606,0,0) then some [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(10763603109415485,12359556319445725),(-8159090380113836,-5439393586742557),(9819591702019339,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7606S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7606S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 7606 1 0,.corner [1,72057594037927936,5,9,0,1,4,12,0] [0]],[0,1,-5,12504222748115971]⟩
def localLedger : Ledger := fun key => if key = (270,7606,1,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12504222748115971),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7606S1O0
namespace FifthStrict.CloudRoute.Crop.P270L7606S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 7606 2 0,.corner [1,72057594037927936,9,9,0,8,5,1,11,6,4,12,1,8,0] [0]],[0,1,-5,12504222748115971]⟩
def localLedger : Ledger := fun key => if key = (270,7606,2,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12504222748115971),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7606S2O0
namespace FifthStrict.CloudRoute.Crop.P270L7609S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)]
def packet : CropRoute.Packet := ⟨#[.land 270 7609 0 0,.corner [1,72057594037927936,8,9,8,5,1,11,4,7,12,2,1,5,1,1,5,1,0,0] [0]],[0,1,-5,12837671426254304]⟩
def localLedger : Ledger := fun key => if key = (270,7609,0,0) then some [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(10763603109415485,12837671426254304),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7609S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7611S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)]
def packet : CropRoute.Packet := ⟨#[.land 270 7611 0 0,.corner [1,72057594037927936,7,9,8,5,1,4,7,12,2,1,4,1,1,5,1,0,0] [0]],[0,1,-5,12627454924863695]⟩
def localLedger : Ledger := fun key => if key = (270,7611,0,0) then some [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(10763603109415485,12627454924863695),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7611S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0006 : List (Ledger × CropRoute.Packet × Box) := [(P270L6061S1O0.localLedger,P270L6061S1O0.packet,P270L6061S1O0.box),(P270L6061S2O0.localLedger,P270L6061S2O0.packet,P270L6061S2O0.box),(P270L6492S0O0.localLedger,P270L6492S0O0.packet,P270L6492S0O0.box),(P270L6492S1O0.localLedger,P270L6492S1O0.packet,P270L6492S1O0.box),(P270L6492S2O0.localLedger,P270L6492S2O0.packet,P270L6492S2O0.box),(P270L6501S0O0.localLedger,P270L6501S0O0.packet,P270L6501S0O0.box),(P270L6501S1O0.localLedger,P270L6501S1O0.packet,P270L6501S1O0.box),(P270L6633S0O0.localLedger,P270L6633S0O0.packet,P270L6633S0O0.box),(P270L6633S1O0.localLedger,P270L6633S1O0.packet,P270L6633S1O0.box),(P270L6633S2O0.localLedger,P270L6633S2O0.packet,P270L6633S2O0.box),(P270L6633S3O0.localLedger,P270L6633S3O0.packet,P270L6633S3O0.box),(P270L7606S0O0.localLedger,P270L7606S0O0.packet,P270L7606S0O0.box),(P270L7606S1O0.localLedger,P270L7606S1O0.packet,P270L7606S1O0.box),(P270L7606S2O0.localLedger,P270L7606S2O0.packet,P270L7606S2O0.box),(P270L7609S0O0.localLedger,P270L7609S0O0.packet,P270L7609S0O0.box),(P270L7611S0O0.localLedger,P270L7611S0O0.packet,P270L7611S0O0.box)]
private theorem batchOK_Part0270Block0006 : CropRoute.batchPackets batchRows_Part0270Block0006 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L6061S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L6061S1O0
namespace FifthStrict.CloudRoute.Crop.P270L6061S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L6061S2O0
namespace FifthStrict.CloudRoute.Crop.P270L6492S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L6492S0O0
namespace FifthStrict.CloudRoute.Crop.P270L6492S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L6492S1O0
namespace FifthStrict.CloudRoute.Crop.P270L6492S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L6492S2O0
namespace FifthStrict.CloudRoute.Crop.P270L6501S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L6501S0O0
namespace FifthStrict.CloudRoute.Crop.P270L6501S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L6501S1O0
namespace FifthStrict.CloudRoute.Crop.P270L6633S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L6633S0O0
namespace FifthStrict.CloudRoute.Crop.P270L6633S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L6633S1O0
namespace FifthStrict.CloudRoute.Crop.P270L6633S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L6633S2O0
namespace FifthStrict.CloudRoute.Crop.P270L6633S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L6633S3O0
namespace FifthStrict.CloudRoute.Crop.P270L7606S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7606S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7606S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7606S1O0
namespace FifthStrict.CloudRoute.Crop.P270L7606S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7606S2O0
namespace FifthStrict.CloudRoute.Crop.P270L7609S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7609S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7611S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0006 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0006 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7611S0O0
