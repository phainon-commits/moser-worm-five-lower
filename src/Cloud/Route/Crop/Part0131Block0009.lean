import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P131L2385S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,8,5,2,1,10,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,0,8,5,1,10,11,2,1,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,8,5,2,1,7,10,11,2,2,6,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,5,1,7,10,0] [0],.corner [1,72057594037927936,8,0,8,5,2,1,7,10,11,2,1,5,1,1,5,1,0,0] [0]],[0,1,2,3,-7,-10763603109415486,2,4,-7,-10763603109415486,-5,-7534522176590841,-1,57772941641565597,-6,-19037877553598949,0,1,2,5,-7,-10763603109415486,2,5,-7,-10763603109415486,-5,-7534522176590841,-1,57772941641565597,-6,-19037877553598949,-2,45982545388184861]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L2385S25O0
namespace FifthStrict.CloudRoute.Crop.P131L2385S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(49519664264199081,56593902016227522),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,8,5,1,10,11,0,2,0,2,1,1,5,1,0,0] [0],.land 131 2385 26 0],[0,1,-7,-12130509727581125]⟩
def localLedger : Ledger := fun key => if key = (131,2385,26,0) then some [(56593902016227524,58951981266903670),(49519664264199081,56593902016227522),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12130509727581125,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2385S26O0
namespace FifthStrict.CloudRoute.Crop.P131L2385S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(49519664264199081,56593902016227522),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,8,5,2,1,10,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,0,8,5,1,10,11,2,1,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,8,5,2,1,7,10,11,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,8,5,1,7,10,11,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,8,5,1,10,11,0] [0],.corner [1,72057594037927936,5,8,5,1,10,0,0] [0]],[0,1,2,3,-7,-10763603109415486,2,4,-7,-10763603109415486,-5,-7534522176590841,-1,57772941641565597,-6,-19037877553598949,5,6,-6,-19037877553598949,-2,53056783140213301]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L2385S27O0
namespace FifthStrict.CloudRoute.Crop.P131L2478S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(2152720621883097,2690900777353871)]
def packet : CropRoute.Packet := ⟨#[.land 131 2478 0 0,.corner [5,43852597023285504,6,2,1,9,10,11,0,0,12748063887144192,5,0,5,2,1,4,0,9224732079141376,6,0,2,6,1,7,4,2,0,3,1,1,2,1,0,0,4764822934138112,5,0,2,1,10,11,0,1467378114218752,7,2,1,9,7,10,11,0,0] [0]],[0,1,-7,-5799369547550012]⟩
def localLedger : Ledger := fun key => if key = (131,2478,0,0) then some [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5799369547550012),(-4079545190056918,-2719696793371279),(2152720621883097,2690900777353871)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2478S0O0
namespace FifthStrict.CloudRoute.Crop.P131L2478S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 131 2478 1 0,.corner [5,43852597023285504,6,2,1,9,10,11,0,0,12748063887144192,5,0,5,2,1,4,0,9224732079141376,6,0,2,6,1,7,4,2,0,3,1,1,2,1,0,0,4764822934138112,5,0,2,1,10,11,0,1467378114218752,7,2,1,9,7,10,11,0,0] [0]],[0,1,-7,-4449624165980445]⟩
def localLedger : Ledger := fun key => if key = (131,2478,1,0) then some [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4449624165980445),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2478S1O0
namespace FifthStrict.CloudRoute.Crop.P131L2499S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,6,12,1,10,4,2,0,3,1,1,5,1,0,0] [0],.land 131 2499 0 0],[0,1,-7,-11118475951413175]⟩
def localLedger : Ledger := fun key => if key = (131,2499,0,0) then some [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-11118475951413175,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2499S0O0
namespace FifthStrict.CloudRoute.Crop.P131L2499S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,6,12,1,10,4,2,0,3,1,1,5,1,0,0] [0],.land 131 2499 1 0,.corner [1,72057594037927936,9,0,5,2,6,12,1,9,10,4,2,0,4,1,1,5,1,0,2,0,3,1,1,1,1,0,0] [0]],[0,1,2,-9,1885767412098905,-7,-11149712197852677]⟩
def localLedger : Ledger := fun key => if key = (131,2499,1,0) then some [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-11149712197852677,-8610882487532389),(-2719696793371279,0),(0,1885767412098905)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2499S1O0
namespace FifthStrict.CloudRoute.Crop.P131L2499S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,6,12,1,10,0] [0],.land 131 2499 3 0],[0,1,-7,-12001909980653516]⟩
def localLedger : Ledger := fun key => if key = (131,2499,3,0) then some [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12001909980653516,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2499S3O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 131 2504 0 0,.corner [1,72057594037927936,8,0,5,2,12,1,7,8,4,2,0,4,1,1,5,1,0,0] [0]],[0,1,-7,-5474520222684165]⟩
def localLedger : Ledger := fun key => if key = (131,2504,0,0) then some [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-5474520222684165),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2504S0O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(0,7074237752028440),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 131 2504 1 0,.corner [1,72057594037927936,7,0,5,2,12,1,8,10,2,0,3,1,1,5,1,0,0] [0]],[0,1,-7,-6087838434337989]⟩
def localLedger : Ledger := fun key => if key = (131,2504,1,0) then some [(56593902016227524,58951981266903670),(0,7074237752028440),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-6087838434337989),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2504S1O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 131 2504 2 0,.corner [1,72057594037927936,8,0,5,2,12,1,7,8,10,2,0,4,1,1,5,1,0,0] [0]],[0,1,-7,-4651029464772096]⟩
def localLedger : Ledger := fun key => if key = (131,2504,2,0) then some [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4651029464772096),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2504S2O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 131 2504 3 0,.corner [1,72057594037927936,8,0,5,2,12,1,7,8,10,2,0,4,1,1,5,1,0,0] [0]],[0,1,-7,-5054992983860005]⟩
def localLedger : Ledger := fun key => if key = (131,2504,3,0) then some [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5054992983860005),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2504S3O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 131 2504 4 0,.corner [1,72057594037927936,8,0,5,2,12,1,7,8,4,2,0,4,1,1,5,1,0,0] [0]],[0,1,-7,-5360602931117724]⟩
def localLedger : Ledger := fun key => if key = (131,2504,4,0) then some [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5360602931117724),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2504S4O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,5,2,12,1,7,10,8,2,0,4,1,1,5,1,0,0] [0],.land 131 2504 5 0,.corner [1,72057594037927936,8,0,5,2,12,1,9,10,4,2,0,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,5,2,12,1,7,8,1,5,0] [0]],[0,1,2,-9,2041535754282575,3,-7,-5836330049259886,-5,-8507123154997475]⟩
def localLedger : Ledger := fun key => if key = (131,2504,5,0) then some [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-8507123154997475,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5836330049259886),(-2719696793371279,0),(0,2041535754282575)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2504S5O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 131 2504 6 0,.corner [1,72057594037927936,7,0,2,12,1,7,8,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-4615789698407847]⟩
def localLedger : Ledger := fun key => if key = (131,2504,6,0) then some [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4615789698407847),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2504S6O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 131 2504 7 0,.corner [1,72057594037927936,7,0,2,12,1,7,8,10,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-5329210319699161]⟩
def localLedger : Ledger := fun key => if key = (131,2504,7,0) then some [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5329210319699161),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2504S7O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0131Block0009 : List (Ledger × CropRoute.Packet × Box) := [(P131L2385S25O0.localLedger,P131L2385S25O0.packet,P131L2385S25O0.box),(P131L2385S26O0.localLedger,P131L2385S26O0.packet,P131L2385S26O0.box),(P131L2385S27O0.localLedger,P131L2385S27O0.packet,P131L2385S27O0.box),(P131L2478S0O0.localLedger,P131L2478S0O0.packet,P131L2478S0O0.box),(P131L2478S1O0.localLedger,P131L2478S1O0.packet,P131L2478S1O0.box),(P131L2499S0O0.localLedger,P131L2499S0O0.packet,P131L2499S0O0.box),(P131L2499S1O0.localLedger,P131L2499S1O0.packet,P131L2499S1O0.box),(P131L2499S3O0.localLedger,P131L2499S3O0.packet,P131L2499S3O0.box),(P131L2504S0O0.localLedger,P131L2504S0O0.packet,P131L2504S0O0.box),(P131L2504S1O0.localLedger,P131L2504S1O0.packet,P131L2504S1O0.box),(P131L2504S2O0.localLedger,P131L2504S2O0.packet,P131L2504S2O0.box),(P131L2504S3O0.localLedger,P131L2504S3O0.packet,P131L2504S3O0.box),(P131L2504S4O0.localLedger,P131L2504S4O0.packet,P131L2504S4O0.box),(P131L2504S5O0.localLedger,P131L2504S5O0.packet,P131L2504S5O0.box),(P131L2504S6O0.localLedger,P131L2504S6O0.packet,P131L2504S6O0.box),(P131L2504S7O0.localLedger,P131L2504S7O0.packet,P131L2504S7O0.box)]
private theorem batchOK_Part0131Block0009 : CropRoute.batchPackets batchRows_Part0131Block0009 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P131L2385S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2385S25O0
namespace FifthStrict.CloudRoute.Crop.P131L2385S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2385S26O0
namespace FifthStrict.CloudRoute.Crop.P131L2385S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2385S27O0
namespace FifthStrict.CloudRoute.Crop.P131L2478S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2478S0O0
namespace FifthStrict.CloudRoute.Crop.P131L2478S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2478S1O0
namespace FifthStrict.CloudRoute.Crop.P131L2499S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2499S0O0
namespace FifthStrict.CloudRoute.Crop.P131L2499S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2499S1O0
namespace FifthStrict.CloudRoute.Crop.P131L2499S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2499S3O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2504S0O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2504S1O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2504S2O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2504S3O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2504S4O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2504S5O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2504S6O0
namespace FifthStrict.CloudRoute.Crop.P131L2504S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0009 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0009 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2504S7O0
