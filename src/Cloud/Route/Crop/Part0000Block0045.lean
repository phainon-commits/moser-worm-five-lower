import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P0L11850S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,5,6,1,11,3,12,4,1,1,0] [0],.land 0 11850 0 0],[0,1,-7,-14402603842051215]⟩
def localLedger : Ledger := fun key => if key = (0,11850,0,0) then some [(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-14402603842051215,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11850S0O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,5,6,10,1,11,12,4,2,1,5,1,1,6,1,0,0] [0],.land 0 11850 1 0],[0,1,-7,-14798938623658328]⟩
def localLedger : Ledger := fun key => if key = (0,11850,1,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14798938623658328,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11850S1O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,41240057412895232,5,0,5,1,7,4,0,30817536625032704,7,3,4,0,9,5,6,1,0] [6,0,0],.land 0 11850 2 0,.corner [1,72057594037927936,5,0,5,1,7,4,0] [0]],[0,1,-7,-13005261537315836,2,-6,-13771840486880808]⟩
def localLedger : Ledger := fun key => if key = (0,11850,2,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13771840486880808),(-13005261537315836,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11850S2O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,1,7,4,0] [0],.corner [1,72057594037927936,8,0,9,5,6,1,11,3,4,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,9,5,6,1,11,4,1,5,0] [0]],[0,1,-1,74279496396298625,2,-3,12379916066049770]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L11850S3O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,6,1,11,4,1,3,0] [0],.land 0 11850 4 0,.corner [1,72057594037927936,8,0,9,5,6,1,11,12,4,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,-9,-632149022703755,-7,-14374001300673800]⟩
def localLedger : Ledger := fun key => if key = (0,11850,4,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14374001300673800,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-632149022703755)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11850S4O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,5,6,10,1,11,3,4,2,0,4,1,1,9,1,0,2,0,3,1,1,1,1,0,0] [0],.land 0 11850 5 0],[0,1,-7,-14807133733828262]⟩
def localLedger : Ledger := fun key => if key = (0,11850,5,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14807133733828262,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11850S5O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,5,6,10,1,11,3,4,2,1,5,1,1,6,1,0,0] [0],.land 0 11850 6 0],[0,1,-7,-14807133733828262]⟩
def localLedger : Ledger := fun key => if key = (0,11850,6,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14807133733828262,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11850S6O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,6,1,11,4,1,3,0] [0],.land 0 11850 7 0,.corner [1,72057594037927936,7,0,9,5,6,1,11,4,1,5,0] [0]],[0,1,2,-9,-2190548697025188,-7,-14774579553993807]⟩
def localLedger : Ledger := fun key => if key = (0,11850,7,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14774579553993807,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2190548697025188)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11850S7O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,6,1,11,4,0] [0],.land 0 11850 8 0],[0,1,0,-9,-2224288944857507,-7,-14751534814844537]⟩
def localLedger : Ledger := fun key => if key = (0,11850,8,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14751534814844537,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2224288944857507)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11850S8O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,6,1,11,4,0] [0],.land 0 11850 9 0,.corner [1,72057594037927936,7,0,5,6,1,11,12,4,0] [0]],[0,1,2,-9,-666026900540687,-7,-14339707650519269]⟩
def localLedger : Ledger := fun key => if key = (0,11850,9,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14339707650519269,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-666026900540687)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11850S9O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,6,1,11,4,0] [0],.land 0 11850 10 0,.corner [1,72057594037927936,7,0,5,6,1,11,12,4,0] [0]],[0,1,2,-9,-698719430955695,-7,-14307422245510576]⟩
def localLedger : Ledger := fun key => if key = (0,11850,10,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-14307422245510576,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-698719430955695)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11850S10O0
namespace FifthStrict.CloudRoute.Crop.P0L11906S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-10198862975142295),(-13185413809033971,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.corner [1,72057594037927936,8,0,9,2,5,10,1,7,4,2,1,5,1,1,2,1,0,0] [0],.land 0 11906 0 0,.corner [1,72057594037927936,5,0,5,1,11,12,0] [0]],[0,0,1,2,3,-9,-1111239068759667,-9,-4221527293205266,-5,-11640637703729318,-4,-18402357316358129]⟩
def localLedger : Ledger := fun key => if key = (0,11906,0,0) then some [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(0,7074237752028440),(-18402357316358129,-16318180760227671),(-11640637703729318,-8610882487532389),(-10878787173485114,-10198862975142295),(-13185413809033971,-12916323731298583),(-2719696793371279,0),(-4221527293205266,-1111239068759667)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11906S0O0
namespace FifthStrict.CloudRoute.Crop.P0L11906S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,4,9,2,5,6,1,11,7,2,2,6,1,1,5,1,0,0] [0],.land 0 11906 1 0],[0,1,-4,-20329407965233243]⟩
def localLedger : Ledger := fun key => if key = (0,11906,1,0) then some [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11906S1O0
namespace FifthStrict.CloudRoute.Crop.P0L11906S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,2,5,6,1,11,7,2,0,3,1,1,2,1,0,0] [0],.land 0 11906 2 0],[0,1,-4,-20329407965233243]⟩
def localLedger : Ledger := fun key => if key = (0,11906,2,0) then some [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11906S2O0
namespace FifthStrict.CloudRoute.Crop.P0L12006S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,55305600613753088,5,0,5,6,1,7,0,16751993424174848,5,0,2,1,7,4,0] [0],.land 0 12006 1 0],[0,1,-5,-12507392561677700]⟩
def localLedger : Ledger := fun key => if key = (0,12006,1,0) then some [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12507392561677700,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L12006S1O0
namespace FifthStrict.CloudRoute.Crop.P0L12353S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-15203589392049374,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,18772191759599104,5,0,5,2,1,4,0,16375985537363456,7,6,1,11,4,0,9,5,0,36909416740965376,7,4,0,9,5,2,6,1,0] [0],.corner [1,72057594037927936,9,0,9,5,2,6,1,11,7,4,2,0,4,1,1,9,1,0,2,0,3,1,1,1,1,0,0] [0]],[0,1,-1,73100456770960552]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L12353S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0000Block0045 : List (Ledger × CropRoute.Packet × Box) := [(P0L11850S0O0.localLedger,P0L11850S0O0.packet,P0L11850S0O0.box),(P0L11850S1O0.localLedger,P0L11850S1O0.packet,P0L11850S1O0.box),(P0L11850S2O0.localLedger,P0L11850S2O0.packet,P0L11850S2O0.box),(P0L11850S3O0.localLedger,P0L11850S3O0.packet,P0L11850S3O0.box),(P0L11850S4O0.localLedger,P0L11850S4O0.packet,P0L11850S4O0.box),(P0L11850S5O0.localLedger,P0L11850S5O0.packet,P0L11850S5O0.box),(P0L11850S6O0.localLedger,P0L11850S6O0.packet,P0L11850S6O0.box),(P0L11850S7O0.localLedger,P0L11850S7O0.packet,P0L11850S7O0.box),(P0L11850S8O0.localLedger,P0L11850S8O0.packet,P0L11850S8O0.box),(P0L11850S9O0.localLedger,P0L11850S9O0.packet,P0L11850S9O0.box),(P0L11850S10O0.localLedger,P0L11850S10O0.packet,P0L11850S10O0.box),(P0L11906S0O0.localLedger,P0L11906S0O0.packet,P0L11906S0O0.box),(P0L11906S1O0.localLedger,P0L11906S1O0.packet,P0L11906S1O0.box),(P0L11906S2O0.localLedger,P0L11906S2O0.packet,P0L11906S2O0.box),(P0L12006S1O0.localLedger,P0L12006S1O0.packet,P0L12006S1O0.box),(P0L12353S0O0.localLedger,P0L12353S0O0.packet,P0L12353S0O0.box)]
private theorem batchOK_Part0000Block0045 : CropRoute.batchPackets batchRows_Part0000Block0045 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P0L11850S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11850S0O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11850S1O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11850S2O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11850S3O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11850S4O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11850S5O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11850S6O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11850S7O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11850S8O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11850S9O0
namespace FifthStrict.CloudRoute.Crop.P0L11850S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11850S10O0
namespace FifthStrict.CloudRoute.Crop.P0L11906S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11906S0O0
namespace FifthStrict.CloudRoute.Crop.P0L11906S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11906S1O0
namespace FifthStrict.CloudRoute.Crop.P0L11906S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11906S2O0
namespace FifthStrict.CloudRoute.Crop.P0L12006S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L12006S1O0
namespace FifthStrict.CloudRoute.Crop.P0L12353S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0045 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0045 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L12353S0O0
