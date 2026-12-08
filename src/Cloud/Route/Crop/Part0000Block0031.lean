import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P0L10536S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,6,1,11,12,4,2,1,4,1,1,6,1,0,0] [0],.land 0 10536 4 0],[0,1,-7,-16646208545566530]⟩
def localLedger : Ledger := fun key => if key = (0,10536,4,0) then some [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16646208545566530,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L10536S4O0
namespace FifthStrict.CloudRoute.Crop.P0L10536S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,6,1,12,0] [0],.land 0 10536 5 0,.corner [2,26856184785427200,7,2,10,1,11,12,4,0,2,0,3,1,1,10,1,0,0,45201409252500736,6,0,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0]],[0,1,2,-9,-174747591877319,-7,-15216325031363622]⟩
def localLedger : Ledger := fun key => if key = (0,10536,5,0) then some [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15216325031363622,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-174747591877319)] else (none)
end FifthStrict.CloudRoute.Crop.P0L10536S5O0
namespace FifthStrict.CloudRoute.Crop.P0L10611S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(14148475504056880,21222713256085320),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,2,1,11,8,0] [0],.corner [1,72057594037927936,7,0,5,2,1,11,7,8,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,0,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0],.land 0 10611 0 0,.corner [1,72057594037927936,7,0,5,2,1,11,7,8,1,1,0] [0]],[0,1,-2,17685594380071100,2,3,2,-9,-954607476599423,2,-7,-10791222064634282,-6,-18858722558982299,-5,-11837780795833626,0,4,-2,17685594380071100,-4,-16556764174663189]⟩
def localLedger : Ledger := fun key => if key = (0,10611,0,0) then some [(63668139768255964,66026219018932111),(14148475504056880,21222713256085320),(7074237752028440,8842797190035550),(-19037877553598949,-16556764174663189),(-11837780795833626,-10763603109415486),(-18858722558982299,-16318180760227671),(-12916323731298583,-10791222064634282),(-1359848396685640,-679924198342820),(-2152720621883098,-954607476599423)] else (none)
end FifthStrict.CloudRoute.Crop.P0L10611S0O0
namespace FifthStrict.CloudRoute.Crop.P0L10611S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 0 10611 1 0,.corner [1,72057594037927936,7,0,5,2,1,11,7,8,1,3,0] [0]],[0,1,-7,-10122378432742653]⟩
def localLedger : Ledger := fun key => if key = (0,10611,1,0) then some [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10122378432742653),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L10611S1O0
namespace FifthStrict.CloudRoute.Crop.P0L10611S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 0 10611 2 0,.corner [1,72057594037927936,7,0,2,1,11,7,8,4,1,1,0] [0]],[0,1,-7,-8838372635365769]⟩
def localLedger : Ledger := fun key => if key = (0,10611,2,0) then some [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8838372635365769),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L10611S2O0
namespace FifthStrict.CloudRoute.Crop.P0L10657S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,11,12,0] [0],.corner [1,72057594037927936,7,0,5,6,1,11,12,4,1,1,0] [0],.land 0 10657 0 0,.corner [1,72057594037927936,6,0,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0]],[0,1,2,3,-9,-270000525436056,-7,-16549978511032638,-5,-12891405494704327]⟩
def localLedger : Ledger := fun key => if key = (0,10657,0,0) then some [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-12891405494704327,-10763603109415486),(-19037877553598949,-16318180760227671),(-16549978511032638,-12916323731298583),(-1359848396685640,-679924198342820),(-2152720621883098,-270000525436056)] else (none)
end FifthStrict.CloudRoute.Crop.P0L10657S0O0
namespace FifthStrict.CloudRoute.Crop.P0L10657S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,8,5,2,1,11,7,4,1,1,0] [0],.land 0 10657 2 0,.corner [1,72057594037927936,7,0,5,2,1,11,7,8,2,1,4,1,1,2,1,0,0] [0]],[0,1,2,-7,-10516985993820677,-6,-21748988684640608]⟩
def localLedger : Ledger := fun key => if key = (0,10657,2,0) then some [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21748988684640608,-16318180760227671),(-12916323731298583,-10516985993820677),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L10657S2O0
namespace FifthStrict.CloudRoute.Crop.P0L10657S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,8,5,2,1,11,7,4,0,2,1,5,1,1,2,1,0,0] [0],.land 0 10657 3 0,.corner [1,72057594037927936,8,0,8,5,2,1,11,7,4,2,2,4,1,1,2,1,0,2,2,6,1,1,4,1,0,0] [0]],[0,1,2,-7,-10642887183851565,-6,-21674935095247829]⟩
def localLedger : Ledger := fun key => if key = (0,10657,3,0) then some [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21674935095247829,-16318180760227671),(-12916323731298583,-10642887183851565),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L10657S3O0
namespace FifthStrict.CloudRoute.Crop.P0L10657S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 0 10657 6 0,.corner [1,72057594037927936,6,0,2,1,11,7,4,1,1,0] [0]],[0,1,-7,-9751392792142142]⟩
def localLedger : Ledger := fun key => if key = (0,10657,6,0) then some [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9751392792142142),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L10657S6O0
namespace FifthStrict.CloudRoute.Crop.P0L11050S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(35371188760142201,42445426512170641),(7074237752028440,8842797190035550),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,1,11,4,0] [0],.corner [1,72057594037927936,6,0,5,2,1,11,4,0] [0],.corner [1,72057594037927936,5,0,5,1,11,4,0] [6,0,2,0,0]],[0,1,-7,-10763603109415486,2,-2,38908307636156421]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L11050S0O0
namespace FifthStrict.CloudRoute.Crop.P0L11050S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,5,1,11,4,2,0,3,1,1,9,1,0,0] [0],.land 0 11050 2 0],[0,1,-7,-12714423396835892]⟩
def localLedger : Ledger := fun key => if key = (0,11050,2,0) then some [(56593902016227524,61310060517579817),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12714423396835892,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11050S2O0
namespace FifthStrict.CloudRoute.Crop.P0L11050S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,6,1,11,4,1,3,0] [0],.land 0 11050 3 0],[0,1,-7,-12008144403689678]⟩
def localLedger : Ledger := fun key => if key = (0,11050,3,0) then some [(56593902016227524,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12008144403689678,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11050S3O0
namespace FifthStrict.CloudRoute.Crop.P0L11102S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,1,11,4,0] [0],.land 0 11102 2 0],[0,1,-7,-12380478962450578]⟩
def localLedger : Ledger := fun key => if key = (0,11102,2,0) then some [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12380478962450578,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11102S2O0
namespace FifthStrict.CloudRoute.Crop.P0L11102S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,1,11,4,0] [0],.land 0 11102 3 0],[0,1,-7,-12565192119583343]⟩
def localLedger : Ledger := fun key => if key = (0,11102,3,0) then some [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12565192119583343,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11102S3O0
namespace FifthStrict.CloudRoute.Crop.P0L11102S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(42445426512170641,49519664264199081),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,8,5,10,1,11,4,0] [0],.corner [1,72057594037927936,6,8,5,1,11,4,0,1,1,0] [0]],[0,1,-2,45982545388184861]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L11102S4O0
namespace FifthStrict.CloudRoute.Crop.P0L11102S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(42445426512170641,49519664264199081),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,11,4,1,3,0] [0],.land 0 11102 5 0],[0,1,-7,-11754803593995190]⟩
def localLedger : Ledger := fun key => if key = (0,11102,5,0) then some [(61310060517579817,66026219018932111),(42445426512170641,49519664264199081),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-11754803593995190,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11102S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0000Block0031 : List (Ledger × CropRoute.Packet × Box) := [(P0L10536S4O0.localLedger,P0L10536S4O0.packet,P0L10536S4O0.box),(P0L10536S5O0.localLedger,P0L10536S5O0.packet,P0L10536S5O0.box),(P0L10611S0O0.localLedger,P0L10611S0O0.packet,P0L10611S0O0.box),(P0L10611S1O0.localLedger,P0L10611S1O0.packet,P0L10611S1O0.box),(P0L10611S2O0.localLedger,P0L10611S2O0.packet,P0L10611S2O0.box),(P0L10657S0O0.localLedger,P0L10657S0O0.packet,P0L10657S0O0.box),(P0L10657S2O0.localLedger,P0L10657S2O0.packet,P0L10657S2O0.box),(P0L10657S3O0.localLedger,P0L10657S3O0.packet,P0L10657S3O0.box),(P0L10657S6O0.localLedger,P0L10657S6O0.packet,P0L10657S6O0.box),(P0L11050S0O0.localLedger,P0L11050S0O0.packet,P0L11050S0O0.box),(P0L11050S2O0.localLedger,P0L11050S2O0.packet,P0L11050S2O0.box),(P0L11050S3O0.localLedger,P0L11050S3O0.packet,P0L11050S3O0.box),(P0L11102S2O0.localLedger,P0L11102S2O0.packet,P0L11102S2O0.box),(P0L11102S3O0.localLedger,P0L11102S3O0.packet,P0L11102S3O0.box),(P0L11102S4O0.localLedger,P0L11102S4O0.packet,P0L11102S4O0.box),(P0L11102S5O0.localLedger,P0L11102S5O0.packet,P0L11102S5O0.box)]
private theorem batchOK_Part0000Block0031 : CropRoute.batchPackets batchRows_Part0000Block0031 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P0L10536S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L10536S4O0
namespace FifthStrict.CloudRoute.Crop.P0L10536S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L10536S5O0
namespace FifthStrict.CloudRoute.Crop.P0L10611S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L10611S0O0
namespace FifthStrict.CloudRoute.Crop.P0L10611S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L10611S1O0
namespace FifthStrict.CloudRoute.Crop.P0L10611S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L10611S2O0
namespace FifthStrict.CloudRoute.Crop.P0L10657S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L10657S0O0
namespace FifthStrict.CloudRoute.Crop.P0L10657S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L10657S2O0
namespace FifthStrict.CloudRoute.Crop.P0L10657S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L10657S3O0
namespace FifthStrict.CloudRoute.Crop.P0L10657S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L10657S6O0
namespace FifthStrict.CloudRoute.Crop.P0L11050S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11050S0O0
namespace FifthStrict.CloudRoute.Crop.P0L11050S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11050S2O0
namespace FifthStrict.CloudRoute.Crop.P0L11050S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11050S3O0
namespace FifthStrict.CloudRoute.Crop.P0L11102S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11102S2O0
namespace FifthStrict.CloudRoute.Crop.P0L11102S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11102S3O0
namespace FifthStrict.CloudRoute.Crop.P0L11102S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11102S4O0
namespace FifthStrict.CloudRoute.Crop.P0L11102S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0031 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0031 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11102S5O0
