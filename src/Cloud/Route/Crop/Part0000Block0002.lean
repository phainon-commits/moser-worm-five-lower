import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P0L1510S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-2421810699618486,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,6,1,4,0,2,0,3,1,1,5,1,0,0] [0],.land 0 1510 0 0],[0,1,-7,-12137853116989530]⟩
def localLedger : Ledger := fun key => if key = (0,1510,0,0) then some [(64847179393594037,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12137853116989530,-10763603109415486),(-6119317785085377,-5439393586742557),(-2421810699618486,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L1510S0O0
namespace FifthStrict.CloudRoute.Crop.P0L1514S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,5,2,10,1,4,0,2,0,3,1,1,5,1,0,0] [12,0,0],.corner [1,72057594037927936,7,9,5,10,1,7,4,0,2,0,3,1,1,5,1,0,0] [0],.corner [2,15927359703461120,5,9,5,10,1,4,0,56130234334466816,4,9,2,1,4,0] [0],.land 0 1514 0 0],[0,1,-2,31834069884127981,2,3,-7,-9245560011210935,-5,-6266800674890588]⟩
def localLedger : Ledger := fun key => if key = (0,1514,0,0) then some [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6266800674890588,-4305441243766195),(-19037877553598949,-16318180760227671),(-9245560011210935,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L1514S0O0
namespace FifthStrict.CloudRoute.Crop.P0L1514S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,54870290396944640,4,9,2,1,4,0,17187303640983296,5,9,2,10,1,4,0] [0],.land 0 1514 1 0,.corner [1,72057594037927936,7,9,5,2,10,1,4,8,2,1,5,1,1,2,1,0,0] [0]],[0,0,1,0,-7,-9572231672630000,-7,-10322725205477887,-6,-21054927777139465,0,-5,-5867314094120255,2,-4,-17731774934722363]⟩
def localLedger : Ledger := fun key => if key = (0,1514,1,0) then some [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-17731774934722363),(-6458161865649292,-5867314094120255),(-21054927777139465,-19037877553598949),(-10322725205477887,-9572231672630000),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L1514S1O0
namespace FifthStrict.CloudRoute.Crop.P0L1514S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,10,1,4,0] [0],.corner [2,54870290396944640,4,9,2,1,4,0,17187303640983296,5,9,2,10,1,4,0] [10,0,4,0,0],.corner [2,15778450495720704,5,9,5,10,1,4,0,56279143542207232,4,9,2,1,4,0] [4,0,10,0,6,0,9,0,2,12,0,0,0]],[0,1,-3,3537118876014220,2,-2,38908307636156421]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L1514S2O0
namespace FifthStrict.CloudRoute.Crop.P0L1514S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,10,1,4,0] [0],.corner [2,54870290396944640,4,9,2,1,4,0,17187303640983296,5,9,2,10,1,4,0] [10,0,4,0,0],.corner [1,72057594037927936,5,9,5,10,1,4,0] [6,0,2,10,0,4,0,12,0,0,0]],[0,1,-3,3537118876014220,2,1,-3,3537118876014220,-2,31834069884127981]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L1514S3O0
namespace FifthStrict.CloudRoute.Crop.P0L2061S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(35371188760142201,42445426512170641),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,13601763154756608,5,9,2,1,12,4,0,8465726549687040,4,9,2,1,4,0,49990104333484288,5,9,2,1,0,12,0] [9,0,0],.corner [3,13601763154756608,5,9,2,1,12,4,0,8465726549687040,4,9,2,1,4,0,49990104333484288,5,9,2,1,0,12,0] [0],.corner [1,72057594037927936,6,9,5,2,1,12,4,2,0,3,1,1,5,1,0,0] [10,6,0,12,0,0,0],.corner [3,12225544333426432,5,9,2,1,12,4,0,9550259294215424,4,9,2,1,4,0,50281790410286080,5,9,2,1,0,12,0] [2,0,9,0,1,10,0,0,0],.corner [3,12148856998330368,5,9,2,1,12,4,0,1324334355772416,5,9,5,1,12,4,0,58584402683825152,5,9,5,2,1,4,0] [0]],[0,1,1,2,1,3,1,-4,-20397725950284588,-5,-11032693187150874,-6,-19037877553598949,-8,-8499052479285246,-8,-8839014578456656,-3,3537118876014220,0,1,1,4,1,3,1,-4,-20397725950284588,-5,-11032693187150874,-6,-19037877553598949,-8,-8499052479285246,-8,-8839014578456656,-3,3537118876014220,-2,38908307636156421]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L2061S0O0
namespace FifthStrict.CloudRoute.Crop.P0L2061S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,2,1,12,4,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,9,5,6,1,12,4,2,0,3,1,1,5,1,0,0] [0],.land 0 2061 1 0],[0,1,2,-7,-15304908314018208,-6,-21347947821566878]⟩
def localLedger : Ledger := fun key => if key = (0,2061,1,0) then some [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-21347947821566878,-16318180760227671),(-15304908314018208,-12916323731298583),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L2061S1O0
namespace FifthStrict.CloudRoute.Crop.P0L2075S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,41699306458231808,5,9,2,1,4,12,0,30358287579696128,5,9,2,1,3,12,0] [0],.land 0 2075 0 0],[0,1,-5,-11116902934135327]⟩
def localLedger : Ledger := fun key => if key = (0,2075,0,0) then some [(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11116902934135327,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L2075S0O0
namespace FifthStrict.CloudRoute.Crop.P0L2075S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(14148475504056880,21222713256085320),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,41699306458231808,5,9,2,1,4,12,0,30358287579696128,5,9,2,1,3,12,0] [0],.land 0 2075 1 0],[0,1,-5,-11795713572434283]⟩
def localLedger : Ledger := fun key => if key = (0,2075,1,0) then some [(70742377520284405,75458536021636699),(14148475504056880,21222713256085320),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11795713572434283,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L2075S1O0
namespace FifthStrict.CloudRoute.Crop.P0L2075S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,41699306458231808,5,9,2,1,4,12,0,30358287579696128,5,9,2,1,3,12,0] [0],.corner [1,72057594037927936,4,9,5,1,12,0] [0],.land 0 2075 2 0],[0,1,2,-7,-15351696030402975,-5,-11124201647835429]⟩
def localLedger : Ledger := fun key => if key = (0,2075,2,0) then some [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11124201647835429,-8610882487532389),(-21757574346970227,-16318180760227671),(-15351696030402975,-12916323731298583),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L2075S2O0
namespace FifthStrict.CloudRoute.Crop.P0L2102S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 2102 0 0,.corner [1,72057594037927936,6,9,5,6,1,3,4,0] [0]],[0,1,-5,-5402593052891446]⟩
def localLedger : Ledger := fun key => if key = (0,2102,0,0) then some [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-5402593052891446),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L2102S0O0
namespace FifthStrict.CloudRoute.Crop.P0L2102S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 2102 1 0,.corner [1,72057594037927936,6,9,5,6,1,3,4,0] [0]],[0,1,-5,-5284427245580529]⟩
def localLedger : Ledger := fun key => if key = (0,2102,1,0) then some [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-5284427245580529),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L2102S1O0
namespace FifthStrict.CloudRoute.Crop.P0L2163S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5381801554707744),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,6,1,3,4,0] [0],.land 0 2163 0 0,.corner [1,72057594037927936,6,9,5,2,1,7,4,1,4,0] [0]],[0,1,2,-7,-8784575156232992,-7,-11356672416568711]⟩
def localLedger : Ledger := fun key => if key = (0,2163,0,0) then some [(70742377520284405,73100456770960552),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5381801554707744),(-19037877553598949,-16318180760227671),(-11356672416568711,-8784575156232992),(-9518938776799475,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L2163S0O0
namespace FifthStrict.CloudRoute.Crop.P0L2163S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,6,1,3,4,0] [0],.land 0 2163 1 0],[0,1,-7,-11607909144517291]⟩
def localLedger : Ledger := fun key => if key = (0,2163,1,0) then some [(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11607909144517291,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L2163S1O0
namespace FifthStrict.CloudRoute.Crop.P0L2591S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70152857707615368,70742377520284405),(28296951008113761,31834069884127981),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5779355685913967,-5439393586742557),(-4574531321501583,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [2,57237097794358016,5,4,9,5,6,1,0,14820496243569920,5,4,9,2,10,1,0] [0],.corner [1,72057594037927936,5,4,9,2,10,1,0] [0],.corner [2,55616037961135872,4,4,9,2,1,0,16441556076792064,5,4,9,2,10,1,0] [0],.corner [1,72057594037927936,6,4,9,5,6,1,7,1,1,0] [0]],[0,1,2,2,3,2,-5,-9687242798473938,-9,-4439986282633889,-8,-5609374636328262,-3,8842797190035550,-2,30065510446120871]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L2591S0O0
namespace FifthStrict.CloudRoute.Crop.P0L2591S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70152857707615368,70742377520284405),(28296951008113761,31834069884127981),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-15069044353181680,-12916323731298583),(-5779355685913967,-5439393586742557),(-4574531321501583,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.land 0 2591 1 0,.corner [2,55616037961135872,4,4,9,2,1,0,16441556076792064,5,4,9,2,10,1,0] [0]],[0,1,-7,-14489924675658257,2,-5,-9509065985696352]⟩
def localLedger : Ledger := fun key => if key = (0,2591,1,0) then some [(70152857707615368,70742377520284405),(28296951008113761,31834069884127981),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-10763603109415486,-9509065985696352),(-19037877553598949,-17678029156913310),(-14489924675658257,-12916323731298583),(-5779355685913967,-5439393586742557),(-4574531321501583,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P0L2591S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0000Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P0L1510S0O0.localLedger,P0L1510S0O0.packet,P0L1510S0O0.box),(P0L1514S0O0.localLedger,P0L1514S0O0.packet,P0L1514S0O0.box),(P0L1514S1O0.localLedger,P0L1514S1O0.packet,P0L1514S1O0.box),(P0L1514S2O0.localLedger,P0L1514S2O0.packet,P0L1514S2O0.box),(P0L1514S3O0.localLedger,P0L1514S3O0.packet,P0L1514S3O0.box),(P0L2061S0O0.localLedger,P0L2061S0O0.packet,P0L2061S0O0.box),(P0L2061S1O0.localLedger,P0L2061S1O0.packet,P0L2061S1O0.box),(P0L2075S0O0.localLedger,P0L2075S0O0.packet,P0L2075S0O0.box),(P0L2075S1O0.localLedger,P0L2075S1O0.packet,P0L2075S1O0.box),(P0L2075S2O0.localLedger,P0L2075S2O0.packet,P0L2075S2O0.box),(P0L2102S0O0.localLedger,P0L2102S0O0.packet,P0L2102S0O0.box),(P0L2102S1O0.localLedger,P0L2102S1O0.packet,P0L2102S1O0.box),(P0L2163S0O0.localLedger,P0L2163S0O0.packet,P0L2163S0O0.box),(P0L2163S1O0.localLedger,P0L2163S1O0.packet,P0L2163S1O0.box),(P0L2591S0O0.localLedger,P0L2591S0O0.packet,P0L2591S0O0.box),(P0L2591S1O0.localLedger,P0L2591S1O0.packet,P0L2591S1O0.box)]
private theorem batchOK_Part0000Block0002 : CropRoute.batchPackets batchRows_Part0000Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P0L1510S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1510S0O0
namespace FifthStrict.CloudRoute.Crop.P0L1514S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1514S0O0
namespace FifthStrict.CloudRoute.Crop.P0L1514S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1514S1O0
namespace FifthStrict.CloudRoute.Crop.P0L1514S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1514S2O0
namespace FifthStrict.CloudRoute.Crop.P0L1514S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L1514S3O0
namespace FifthStrict.CloudRoute.Crop.P0L2061S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L2061S0O0
namespace FifthStrict.CloudRoute.Crop.P0L2061S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L2061S1O0
namespace FifthStrict.CloudRoute.Crop.P0L2075S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L2075S0O0
namespace FifthStrict.CloudRoute.Crop.P0L2075S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L2075S1O0
namespace FifthStrict.CloudRoute.Crop.P0L2075S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L2075S2O0
namespace FifthStrict.CloudRoute.Crop.P0L2102S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L2102S0O0
namespace FifthStrict.CloudRoute.Crop.P0L2102S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L2102S1O0
namespace FifthStrict.CloudRoute.Crop.P0L2163S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L2163S0O0
namespace FifthStrict.CloudRoute.Crop.P0L2163S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L2163S1O0
namespace FifthStrict.CloudRoute.Crop.P0L2591S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L2591S0O0
namespace FifthStrict.CloudRoute.Crop.P0L2591S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L2591S1O0
