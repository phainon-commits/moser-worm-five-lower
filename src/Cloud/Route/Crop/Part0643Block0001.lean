import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P643L2016S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,7,1,10,4,2,0,3,1,1,2,1,0,0] [0],.land 643 2016 5 0,.corner [1,72057594037927936,8,11,2,7,12,1,5,10,4,2,0,4,1,1,2,1,0,0] [0]],[0,1,0,-9,1601627024984786,2,-7,-4738766070696737,-7,-6513484083471911]⟩
def localLedger : Ledger := fun key => if key = (643,2016,5,0) then some [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-16318180760227671,-13598483966856393),(-6513484083471911,-4738766070696737),(-8159090380113836,-5439393586742557),(0,1601627024984786)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2016S5O0
namespace FifthStrict.CloudRoute.Crop.P643L2016S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,1,10,4,0] [10,0,0],.corner [1,72057594037927936,6,11,6,2,7,1,10,1,3,0] [0],.corner [1,72057594037927936,9,11,6,2,7,12,1,5,10,4,2,0,4,1,1,6,1,0,2,2,5,1,1,10,1,0,0] [0],.land 643 2016 6 0,.corner [1,72057594037927936,9,11,0,6,2,7,12,1,10,4,2,0,4,1,1,0,1,0,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,11,2,7,12,1,5,10,0] [0],.corner [1,72057594037927936,5,11,2,7,1,10,0] [0],.corner [1,72057594037927936,6,11,2,7,12,1,10,0] [0]],[0,1,1,2,3,1,-9,395632220065244,-9,32865468640698,4,-8,-6169120120988712,-8,-6984021613691461,5,-7,-5912730554490480,-7,-6316672456300178,6,5,-7,-6458161865649292,6,7,-7,-6458161865649292,-2,336026293221350912,-6,-15563354404250282,-4,-20156079907958471]⟩
def localLedger : Ledger := fun key => if key = (643,2016,6,0) then some [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-20156079907958471,-19037877553598949),(-6458161865649292,-5919981710178518),(-16318180760227671,-15563354404250282),(-6316672456300178,-5912730554490480),(-6984021613691461,-6169120120988712),(32865468640698,395632220065244)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2016S6O0
namespace FifthStrict.CloudRoute.Crop.P643L2016S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,7,1,10,0] [0],.land 643 2016 7 0],[0,1,-7,-7486857519286632]⟩
def localLedger : Ledger := fun key => if key = (643,2016,7,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-7486857519286632,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2016S7O0
namespace FifthStrict.CloudRoute.Crop.P643L2016S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,12,1,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,11,2,1,8,5,10,1,1,0] [6,0,0],.land 643 2016 8 0,.corner [1,72057594037927936,7,11,2,12,1,8,5,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-2,336026293221350912,2,3,-7,-2009862838823203,-5,-4924047041670521]⟩
def localLedger : Ledger := fun key => if key = (643,2016,8,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-4924047041670521,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2009862838823203),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2016S8O0
namespace FifthStrict.CloudRoute.Crop.P643L2016S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [3,18300503884585728,4,0,2,1,4,0,38859778528229888,6,11,2,1,8,5,10,0,14897311625112320,6,11,2,12,1,5,10,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P643L2016S9O0
namespace FifthStrict.CloudRoute.Crop.P643L2016S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,12,1,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,11,2,1,8,5,10,1,1,0] [6,9,0,0,0],.land 643 2016 12 0,.corner [1,72057594037927936,7,11,2,12,1,8,5,10,2,0,3,1,1,2,1,0,0] [0]],[0,1,-2,336026293221350912,2,3,-7,-2839996586329628,-5,-5067288891706638]⟩
def localLedger : Ledger := fun key => if key = (643,2016,12,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-5067288891706638,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2839996586329628),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2016S12O0
namespace FifthStrict.CloudRoute.Crop.P643L2016S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,0,2,1,8,5,10,2,0,3,1,1,0,1,0,0] [0],.land 643 2016 13 0,.corner [1,72057594037927936,8,11,0,2,12,1,8,5,10,2,0,4,1,1,0,1,0,0] [0]],[0,1,2,-7,-2839998027481509,-5,-5198742839934089]⟩
def localLedger : Ledger := fun key => if key = (643,2016,13,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-10878787173485114),(-5198742839934089,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2839998027481509),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2016S13O0
namespace FifthStrict.CloudRoute.Crop.P643L2052S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,6,2,7,1,4,10,2,0,3,1,1,6,1,0,0] [0],.land 643 2052 0 0],[0,1,-7,-6530242518117312]⟩
def localLedger : Ledger := fun key => if key = (643,2052,0,0) then some [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-13598483966856393,-10878787173485114),(-6530242518117312,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2052S0O0
namespace FifthStrict.CloudRoute.Crop.P643L2052S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,6,2,7,1,4,10,2,0,3,1,1,6,1,0,0] [0],.land 643 2052 1 0],[0,1,-7,-7435533056781237]⟩
def localLedger : Ledger := fun key => if key = (643,2052,1,0) then some [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-7435533056781237,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2052S1O0
namespace FifthStrict.CloudRoute.Crop.P643L2052S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,1,5,10,0] [0],.land 643 2052 2 0,.corner [1,72057594037927936,6,11,2,1,8,5,10,1,1,0] [0]],[0,1,2,-7,-2703367461698373,-5,-4974993922383158]⟩
def localLedger : Ledger := fun key => if key = (643,2052,2,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4974993922383158,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2703367461698373),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2052S2O0
namespace FifthStrict.CloudRoute.Crop.P643L2052S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,1,5,10,0] [0],.land 643 2052 3 0,.corner [1,72057594037927936,6,11,2,1,8,5,10,1,1,0] [0]],[0,1,2,-7,-2703368902850254,-5,-5114939858067979]⟩
def localLedger : Ledger := fun key => if key = (643,2052,3,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-5114939858067979,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2703368902850254),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2052S3O0
namespace FifthStrict.CloudRoute.Crop.P643L2104S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 2104 0 0,.corner [1,72057594037927936,8,11,0,6,2,7,1,9,10,1,7,0] [0]],[0,1,-9,4084918344700341]⟩
def localLedger : Ledger := fun key => if key = (643,2104,0,0) then some [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4084918344700341)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2104S0O0
namespace FifthStrict.CloudRoute.Crop.P643L2104S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,0,2,7,1,9,10,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,11,6,2,7,1,9,10,1,3,0] [0],.land 643 2104 1 0,.corner [1,72057594037927936,7,11,0,2,7,1,9,10,1,5,0] [0]],[0,1,2,3,-9,4143016941621242,-7,-7234571632768860,-5,-6388703389028312]⟩
def localLedger : Ledger := fun key => if key = (643,2104,1,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6388703389028312,-4305441243766195),(-13598483966856393,-10878787173485114),(-7234571632768860,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4143016941621242)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2104S1O0
namespace FifthStrict.CloudRoute.Crop.P643L2104S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,6,2,7,1,9,10,1,1,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,11,6,2,1,9,10,2,1,4,1,1,2,1,0,0] [0],.corner [4,28751573181477632,7,6,2,7,1,9,10,11,0,12967207206958080,4,0,2,1,4,0,14797933558874112,6,6,2,1,9,10,11,0,15540880090618112,6,11,6,2,7,1,10,0] [0],.corner [1,72057594037927936,7,11,6,2,1,9,5,10,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,11,6,2,1,9,4,10,1,1,0] [0]],[0,1,1,2,2,3,-5,-4843621399236970,-5,-5381801554707744,4,-3,224607048626902978,-1,58362461454234633,-1,57772941641565597,-7,-6458161865649292,0,1,1,2,2,5,-5,-4843621399236970,-5,-5381801554707744,2,2,5,-5,-4843621399236970,-5,-5381801554707744,-2,337794852659358022,-1,58362461454234633,-1,57772941641565597,-7,-6458161865649292,-2,336026293221350912]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P643L2104S2O0
namespace FifthStrict.CloudRoute.Crop.P643L2104S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,6,2,7,1,9,10,1,3,0] [0],.land 643 2104 3 0],[0,1,-7,-8273422363133965]⟩
def localLedger : Ledger := fun key => if key = (643,2104,3,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8273422363133965,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2104S3O0
namespace FifthStrict.CloudRoute.Crop.P643L2282S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(332489174345336692,339563412097365133),(221954209469892313,222838489188895868),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,11,2,1,10,0] [0],.land 643 2282 0 0],[0,1,-5,-6307571582173188]⟩
def localLedger : Ledger := fun key => if key = (643,2282,0,0) then some [(70742377520284405,73100456770960552),(332489174345336692,339563412097365133),(221954209469892313,222838489188895868),(-16318180760227671,-13598483966856393),(-6307571582173188,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P643L2282S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0643Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P643L2016S5O0.localLedger,P643L2016S5O0.packet,P643L2016S5O0.box),(P643L2016S6O0.localLedger,P643L2016S6O0.packet,P643L2016S6O0.box),(P643L2016S7O0.localLedger,P643L2016S7O0.packet,P643L2016S7O0.box),(P643L2016S8O0.localLedger,P643L2016S8O0.packet,P643L2016S8O0.box),(P643L2016S9O0.localLedger,P643L2016S9O0.packet,P643L2016S9O0.box),(P643L2016S12O0.localLedger,P643L2016S12O0.packet,P643L2016S12O0.box),(P643L2016S13O0.localLedger,P643L2016S13O0.packet,P643L2016S13O0.box),(P643L2052S0O0.localLedger,P643L2052S0O0.packet,P643L2052S0O0.box),(P643L2052S1O0.localLedger,P643L2052S1O0.packet,P643L2052S1O0.box),(P643L2052S2O0.localLedger,P643L2052S2O0.packet,P643L2052S2O0.box),(P643L2052S3O0.localLedger,P643L2052S3O0.packet,P643L2052S3O0.box),(P643L2104S0O0.localLedger,P643L2104S0O0.packet,P643L2104S0O0.box),(P643L2104S1O0.localLedger,P643L2104S1O0.packet,P643L2104S1O0.box),(P643L2104S2O0.localLedger,P643L2104S2O0.packet,P643L2104S2O0.box),(P643L2104S3O0.localLedger,P643L2104S3O0.packet,P643L2104S3O0.box),(P643L2282S0O0.localLedger,P643L2282S0O0.packet,P643L2282S0O0.box)]
private theorem batchOK_Part0643Block0001 : CropRoute.batchPackets batchRows_Part0643Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P643L2016S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2016S5O0
namespace FifthStrict.CloudRoute.Crop.P643L2016S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2016S6O0
namespace FifthStrict.CloudRoute.Crop.P643L2016S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2016S7O0
namespace FifthStrict.CloudRoute.Crop.P643L2016S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2016S8O0
namespace FifthStrict.CloudRoute.Crop.P643L2016S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2016S9O0
namespace FifthStrict.CloudRoute.Crop.P643L2016S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2016S12O0
namespace FifthStrict.CloudRoute.Crop.P643L2016S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2016S13O0
namespace FifthStrict.CloudRoute.Crop.P643L2052S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2052S0O0
namespace FifthStrict.CloudRoute.Crop.P643L2052S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2052S1O0
namespace FifthStrict.CloudRoute.Crop.P643L2052S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2052S2O0
namespace FifthStrict.CloudRoute.Crop.P643L2052S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2052S3O0
namespace FifthStrict.CloudRoute.Crop.P643L2104S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2104S0O0
namespace FifthStrict.CloudRoute.Crop.P643L2104S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2104S1O0
namespace FifthStrict.CloudRoute.Crop.P643L2104S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2104S2O0
namespace FifthStrict.CloudRoute.Crop.P643L2104S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2104S3O0
namespace FifthStrict.CloudRoute.Crop.P643L2282S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L2282S0O0
