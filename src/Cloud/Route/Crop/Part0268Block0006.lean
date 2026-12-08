import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P268L2852S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,14014149738106880,7,6,4,12,9,2,10,1,0,58043444299821056,6,6,4,12,9,2,1,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P268L2852S3O0
namespace FifthStrict.CloudRoute.Crop.P268L2852S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,14617091301865472,7,6,4,12,9,2,10,1,0,57440502736062464,6,9,2,1,6,4,12,0] [0],.corner [1,72057594037927936,7,9,2,10,1,6,4,0,1,1,0] [0],.land 268 2852 4 0,.corner [1,72057594037927936,7,9,2,10,1,6,4,12,1,4,0] [0]],[0,1,2,-9,-3219954117963802,3,-7,5984451639564252,3,-6,-6969963897670601,-5,3364000130749381]⟩
def localLedger : Ledger := fun key => if key = (268,2852,4,0) then some [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(3364000130749381,4305441243766194),(-10878787173485114,-6969963897670601),(4305441243766194,5984451639564252),(-10878787173485114,-5439393586742557),(-3219954117963802,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L2852S4O0
namespace FifthStrict.CloudRoute.Crop.P268L2852S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,14617091301865216,7,6,4,12,9,2,10,1,0,57440502736062720,6,9,2,1,6,4,12,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P268L2852S5O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,5381801554707742),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,4,12,1,1,0] [0],.corner [1,72057594037927936,7,9,8,10,1,6,4,0,2,0,4,1,1,8,1,0,0] [0],.land 268 2865 0 0],[0,1,2,-9,-3765304004041350,-7,2740066394341889]⟩
def localLedger : Ledger := fun key => if key = (268,2865,0,0) then some [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,5381801554707742),(-10878787173485114,-8159090380113836),(2740066394341889,4305441243766194),(-10878787173485114,-5439393586742557),(-3765304004041350,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L2865S0O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,10,1,4,12,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,9,8,5,1,6,4,12,1,6,0] [0],.corner [1,72057594037927936,6,9,8,5,1,4,12,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,9,8,1,4,12,0] [0]],[0,1,2,-5,6458161865649291,3,-1,17685594380071100,-3,10611356628042660,4,-2,137947636164554584]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P268L2865S1O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,10,1,4,12,0] [0],.corner [1,72057594037927936,6,9,8,5,1,4,12,1,4,0] [0],.corner [1,72057594037927936,7,9,8,5,10,1,4,0,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,9,8,5,10,1,4,12,1,5,0] [0],.corner [1,72057594037927936,7,9,8,5,1,6,4,12,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,9,8,1,4,12,0] [6,0,0]],[0,1,2,-8,-8159090380113836,3,-5,4843621399236968,3,-5,5381801554707742,4,-6,-8159090380113836,1,-5,6458161865649291,5,-1,17685594380071100,-3,10611356628042660,6,-2,137947636164554584]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P268L2865S2O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,1,6,4,0,2,1,4,1,1,1,1,0,0] [0],.land 268 2865 6 0],[0,1,-5,4463063627844459]⟩
def localLedger : Ledger := fun key => if key = (268,2865,6,0) then some [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(4463063627844459,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L2865S6O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,1,6,4,0,12,1,1,0] [0],.corner [1,72057594037927936,8,9,2,1,11,6,4,0,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,1,11,6,4,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,9,1,6,4,0,0] [0],.corner [1,72057594037927936,5,9,1,6,4,0,0] [10,0,6,0,0],.land 268 2865 8 0],[0,1,-9,-2152720621883098,2,-8,-8159090380113836,3,-1,17685594380071100,4,-6,-8159090380113836,5,-2,130873398412526144,2,-3,24759832132099540,4,6,-9,-1681270842523027,4,-7,6465344566622992,4,-6,-6233277320416321,4,-5,7005541614150888,-5,4523772871397354]⟩
def localLedger : Ledger := fun key => if key = (268,2865,8,0) then some [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-16318180760227671,-13598483966856393),(4523772871397354,7005541614150888),(-10878787173485114,-6233277320416321),(4305441243766194,6465344566622992),(-10878787173485114,-5439393586742557),(-1681270842523027,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L2865S8O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,6,4,0,0] [0],.land 268 2865 9 0],[0,1,-9,-2429206330782567,0,-7,7576774588006860,0,-5,7737455096376095]⟩
def localLedger : Ledger := fun key => if key = (268,2865,9,0) then some [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(4305441243766194,7737455096376095),(-10878787173485114,-5439393586742557),(4305441243766194,7576774588006860),(-10878787173485114,-5439393586742557),(-2429206330782567,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L2865S9O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,1,6,4,0,12,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,6,4,0,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,1,11,6,4,0,0] [0],.corner [1,72057594037927936,4,9,1,4,0,0] [0],.corner [1,72057594037927936,5,9,1,6,4,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,9,1,6,4,0,12,1,1,0] [0],.corner [1,72057594037927936,7,9,8,1,6,4,0,12,2,0,3,1,1,8,1,0,0] [0]],[0,1,-9,-2152720621883098,2,-8,-8159090380113836,0,1,-9,-2152720621883098,2,-8,-8159090380113836,-5,4843621399236968,3,-5,5381801554707742,4,-6,-8159090380113836,4,-5,6458161865649291,5,-1,17685594380071100,2,-3,24759832132099540,6,1,-9,-2152720621883098,2,-8,-8159090380113836,0,7,-9,-2152720621883098,2,-8,-8159090380113836,-5,4843621399236968,3,-5,5381801554707742,4,-6,-8159090380113836,4,-5,6458161865649291,5,-1,17685594380071100,2,-3,24759832132099540,-2,137947636164554584]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P268L2865S10O0
namespace FifthStrict.CloudRoute.Crop.P268L2881S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,10,1,4,0] [0],.corner [1,72057594037927936,8,0,9,2,8,10,1,6,4,2,0,4,1,1,9,1,0,0] [0],.land 268 2881 0 0],[0,1,2,-9,-3263555447540212,-7,2288898665975675]⟩
def localLedger : Ledger := fun key => if key = (268,2881,0,0) then some [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(2288898665975675,4305441243766194),(-5439393586742557,-2719696793371279),(-3263555447540212,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L2881S0O0
namespace FifthStrict.CloudRoute.Crop.P268L2881S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,8,10,1,4,1,6,0] [0],.corner [1,72057594037927936,8,0,9,2,8,10,1,6,4,2,0,4,1,1,9,1,0,0] [0],.land 268 2881 1 0],[0,1,2,-9,-4033496604442995,-7,1220835786987594]⟩
def localLedger : Ledger := fun key => if key = (268,2881,1,0) then some [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(1220835786987594,4305441243766194),(-5439393586742557,-2719696793371279),(-4033496604442995,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L2881S1O0
namespace FifthStrict.CloudRoute.Crop.P268L2881S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,8,5,10,1,4,1,7,0] [0],.corner [1,72057594037927936,8,0,9,2,8,10,1,6,4,0] [0],.land 268 2881 2 0],[0,1,2,-9,-4298185764622516,-7,177392826154451]⟩
def localLedger : Ledger := fun key => if key = (268,2881,2,0) then some [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-10878787173485114,-8159090380113836),(177392826154451,4305441243766194),(-5439393586742557,-2719696793371279),(-4298185764622516,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L2881S2O0
namespace FifthStrict.CloudRoute.Crop.P268L2881S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 268 2881 3 0,.corner [1,72057594037927936,7,0,9,2,10,1,6,4,1,5,0] [0]],[0,1,-7,3925402287050759]⟩
def localLedger : Ledger := fun key => if key = (268,2881,3,0) then some [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-10878787173485114,-8159090380113836),(0,3925402287050759),(-5439393586742557,-2719696793371279),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L2881S3O0
namespace FifthStrict.CloudRoute.Crop.P268L2946S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12379916066049769),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,-5099431487571148),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,8,5,1,11,4,0,0] [0],.land 268 2946 0 0],[0,1,-7,2662053240156727]⟩
def localLedger : Ledger := fun key => if key = (268,2946,0,0) then some [(11790396253380733,12379916066049769),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(2662053240156727,4305441243766194),(-5439393586742557,-5099431487571148),(-538180155470775,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L2946S0O0
namespace FifthStrict.CloudRoute.Crop.P268L2946S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,1,11,4,0,0] [0],.land 268 2946 1 0],[0,1,-7,2635077038676748]⟩
def localLedger : Ledger := fun key => if key = (268,2946,1,0) then some [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(2635077038676748,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L2946S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0268Block0006 : List (Ledger × CropRoute.Packet × Box) := [(P268L2852S3O0.localLedger,P268L2852S3O0.packet,P268L2852S3O0.box),(P268L2852S4O0.localLedger,P268L2852S4O0.packet,P268L2852S4O0.box),(P268L2852S5O0.localLedger,P268L2852S5O0.packet,P268L2852S5O0.box),(P268L2865S0O0.localLedger,P268L2865S0O0.packet,P268L2865S0O0.box),(P268L2865S1O0.localLedger,P268L2865S1O0.packet,P268L2865S1O0.box),(P268L2865S2O0.localLedger,P268L2865S2O0.packet,P268L2865S2O0.box),(P268L2865S6O0.localLedger,P268L2865S6O0.packet,P268L2865S6O0.box),(P268L2865S8O0.localLedger,P268L2865S8O0.packet,P268L2865S8O0.box),(P268L2865S9O0.localLedger,P268L2865S9O0.packet,P268L2865S9O0.box),(P268L2865S10O0.localLedger,P268L2865S10O0.packet,P268L2865S10O0.box),(P268L2881S0O0.localLedger,P268L2881S0O0.packet,P268L2881S0O0.box),(P268L2881S1O0.localLedger,P268L2881S1O0.packet,P268L2881S1O0.box),(P268L2881S2O0.localLedger,P268L2881S2O0.packet,P268L2881S2O0.box),(P268L2881S3O0.localLedger,P268L2881S3O0.packet,P268L2881S3O0.box),(P268L2946S0O0.localLedger,P268L2946S0O0.packet,P268L2946S0O0.box),(P268L2946S1O0.localLedger,P268L2946S1O0.packet,P268L2946S1O0.box)]
private theorem batchOK_Part0268Block0006 : CropRoute.batchPackets batchRows_Part0268Block0006 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P268L2852S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2852S3O0
namespace FifthStrict.CloudRoute.Crop.P268L2852S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2852S4O0
namespace FifthStrict.CloudRoute.Crop.P268L2852S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2852S5O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2865S0O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2865S1O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2865S2O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2865S6O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2865S8O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2865S9O0
namespace FifthStrict.CloudRoute.Crop.P268L2865S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2865S10O0
namespace FifthStrict.CloudRoute.Crop.P268L2881S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2881S0O0
namespace FifthStrict.CloudRoute.Crop.P268L2881S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2881S1O0
namespace FifthStrict.CloudRoute.Crop.P268L2881S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2881S2O0
namespace FifthStrict.CloudRoute.Crop.P268L2881S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2881S3O0
namespace FifthStrict.CloudRoute.Crop.P268L2946S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2946S0O0
namespace FifthStrict.CloudRoute.Crop.P268L2946S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0006 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0006 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L2946S1O0
