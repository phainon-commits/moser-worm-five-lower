import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L6283S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(67205258644270184,68384298269608258),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,54548395571621376,5,9,2,1,4,0,0,17509198466306560,6,2,1,11,4,0,9,0] [0],.land 768 6283 0 0],[0,1,-5,-12388305137739037]⟩
def localLedger : Ledger := fun key => if key = (768,6283,0,0) then some [(67205258644270184,68384298269608258),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(-12388305137739037,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6283S0O0
namespace FifthStrict.CloudRoute.Crop.P768L6283S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,54548395571621376,5,9,2,1,4,0,0,17509198466306560,6,2,1,11,4,0,9,0] [0],.land 768 6283 1 0,.corner [1,72057594037927936,6,9,2,1,8,5,0,0] [0]],[0,1,2,-7,-9022423583209325,-5,-11727698409421883]⟩
def localLedger : Ledger := fun key => if key = (768,6283,1,0) then some [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-11727698409421883,-10763603109415486),(-16318180760227671,-13598483966856393),(-10763603109415486,-9022423583209325),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6283S1O0
namespace FifthStrict.CloudRoute.Crop.P768L6513S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,11495636347046215),(-20397725950284588,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,9,6,2,1,11,5,2,0,3,1,1,9,1,0,0] [0],.land 768 6513 0 0,.corner [1,72057594037927936,8,4,9,6,2,7,1,11,5,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,-9,-2829958963480145,0,-7,-7610946460827466,-5,-7369678901014034]⟩
def localLedger : Ledger := fun key => if key = (768,6513,0,0) then some [(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,11495636347046215),(-20397725950284588,-19037877553598949),(-7369678901014034,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-7610946460827466),(-6119317785085377,-5439393586742557),(-4305441243766195,-2829958963480145)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6513S0O0
namespace FifthStrict.CloudRoute.Crop.P768L6516S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 6516 1 0,.corner [1,72057594037927936,8,4,9,6,2,1,11,8,5,2,1,5,1,1,6,1,0,0] [0]],[0,1,-7,-4426699763013219]⟩
def localLedger : Ledger := fun key => if key = (768,6516,1,0) then some [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4426699763013219),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6516S1O0
namespace FifthStrict.CloudRoute.Crop.P768L6545S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,9,2,10,1,8,5,1,1,0] [0],.land 768 6545 2 0,.corner [3,39573015216609792,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0,32478713205354240,6,9,2,10,1,3,4,0,5865615963904,5,4,9,2,10,1,0] [0]],[0,1,2,-7,-2386030141010980,-5,-3370137276033592]⟩
def localLedger : Ledger := fun key => if key = (768,6545,2,0) then some [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-3370137276033592,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-2386030141010980),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6545S2O0
namespace FifthStrict.CloudRoute.Crop.P768L6545S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-4305441243766195,-2152720621883098),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 6545 3 0,.corner [1,72057594037927936,7,4,9,6,2,10,1,8,0] [0]],[0,1,-7,-5121137531731180]⟩
def localLedger : Ledger := fun key => if key = (768,6545,3,0) then some [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-4305441243766195,-2152720621883098),(-21757574346970227,-19037877553598949),(-8610882487532389,-5121137531731180),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6545S3O0
namespace FifthStrict.CloudRoute.Crop.P768L6553S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-7479166181771017,-6799241983428197),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,6,7,1,4,2,1,4,1,1,6,1,0,0] [0],.land 768 6553 0 0,.corner [1,72057594037927936,7,9,5,6,7,1,3,4,2,2,5,1,1,7,1,0,0] [0]],[0,1,-7,-15050687681100518,2,-5,-4695577631134164]⟩
def localLedger : Ledger := fun key => if key = (768,6553,0,0) then some [(68384298269608258,70742377520284405),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-8610882487532389,-4695577631134164),(-21757574346970227,-16318180760227671),(-15050687681100518,-12916323731298583),(-7479166181771017,-6799241983428197),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6553S0O0
namespace FifthStrict.CloudRoute.Crop.P768L6553S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,6,7,1,3,4,0] [0],.land 768 6553 2 0],[0,1,-7,-12028450954265506]⟩
def localLedger : Ledger := fun key => if key = (768,6553,2,0) then some [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-12028450954265506,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6553S2O0
namespace FifthStrict.CloudRoute.Crop.P768L6553S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,6,7,1,3,4,0] [0],.land 768 6553 3 0],[0,1,-7,-11615952213163805,0,-5,-84656143779519]⟩
def localLedger : Ledger := fun key => if key = (768,6553,3,0) then some [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,-84656143779519),(-16318180760227671,-10878787173485114),(-11615952213163805,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6553S3O0
namespace FifthStrict.CloudRoute.Crop.P768L6643S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,6,2,1,8,5,4,0,2,0,4,1,1,6,1,0,0] [0],.land 768 6643 0 0],[0,1,-5,-8535466289036353]⟩
def localLedger : Ledger := fun key => if key = (768,6643,0,0) then some [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8535466289036353,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6643S0O0
namespace FifthStrict.CloudRoute.Crop.P768L6643S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,6,2,10,1,5,4,0,2,0,4,1,1,6,1,0,0] [0],.land 768 6643 1 0],[0,1,0,-7,-7277055349061740,-5,-7661595023100786]⟩
def localLedger : Ledger := fun key => if key = (768,6643,1,0) then some [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-7661595023100786,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-7277055349061740),(-5779355685913967,-5439393586742557),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6643S1O0
namespace FifthStrict.CloudRoute.Crop.P768L6643S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,1,8,5,4,0,1,1,0] [0],.land 768 6643 2 0],[0,1,-5,-8487139422442936]⟩
def localLedger : Ledger := fun key => if key = (768,6643,2,0) then some [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8487139422442936,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6643S2O0
namespace FifthStrict.CloudRoute.Crop.P768L6643S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,1,8,4,0,1,1,0] [0],.land 768 6643 3 0,.corner [1,72057594037927936,6,9,2,10,1,8,4,0] [0]],[0,1,2,-7,-6840147097979691,-5,-7616660628034674]⟩
def localLedger : Ledger := fun key => if key = (768,6643,3,0) then some [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-7616660628034674,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6840147097979691),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6643S3O0
namespace FifthStrict.CloudRoute.Crop.P768L6695S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,12379916066049770),(-19037877553598949,-17678029156913310),(-7534522176590841,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.land 768 6695 0 0,.corner [1,72057594037927936,9,9,6,2,1,11,8,5,4,0,2,0,4,1,1,6,1,0,2,0,3,1,1,8,1,0,0] [0]],[0,1,-7,-6785676600918600]⟩
def localLedger : Ledger := fun key => if key = (768,6695,0,0) then some [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,12379916066049770),(-19037877553598949,-17678029156913310),(-7534522176590841,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6785676600918600),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6695S0O0
namespace FifthStrict.CloudRoute.Crop.P768L6870S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,1,8,5,4,1,1,0] [0],.land 768 6870 5 0],[0,1,-5,-3620069761530085]⟩
def localLedger : Ledger := fun key => if key = (768,6870,5,0) then some [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-3620069761530085,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6870S5O0
namespace FifthStrict.CloudRoute.Crop.P768L6941S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,68384298269608258),(367860363105478894,374934600857507334),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,6,7,1,11,4,0] [0],.land 768 6941 0 0],[0,1,-7,-11379938372531678]⟩
def localLedger : Ledger := fun key => if key = (768,6941,0,0) then some [(66026219018932111,68384298269608258),(367860363105478894,374934600857507334),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-11379938372531678,-8610882487532389),(-8159090380113836,-6799241983428197),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L6941S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0009 : List (Ledger × CropRoute.Packet × Box) := [(P768L6283S0O0.localLedger,P768L6283S0O0.packet,P768L6283S0O0.box),(P768L6283S1O0.localLedger,P768L6283S1O0.packet,P768L6283S1O0.box),(P768L6513S0O0.localLedger,P768L6513S0O0.packet,P768L6513S0O0.box),(P768L6516S1O0.localLedger,P768L6516S1O0.packet,P768L6516S1O0.box),(P768L6545S2O0.localLedger,P768L6545S2O0.packet,P768L6545S2O0.box),(P768L6545S3O0.localLedger,P768L6545S3O0.packet,P768L6545S3O0.box),(P768L6553S0O0.localLedger,P768L6553S0O0.packet,P768L6553S0O0.box),(P768L6553S2O0.localLedger,P768L6553S2O0.packet,P768L6553S2O0.box),(P768L6553S3O0.localLedger,P768L6553S3O0.packet,P768L6553S3O0.box),(P768L6643S0O0.localLedger,P768L6643S0O0.packet,P768L6643S0O0.box),(P768L6643S1O0.localLedger,P768L6643S1O0.packet,P768L6643S1O0.box),(P768L6643S2O0.localLedger,P768L6643S2O0.packet,P768L6643S2O0.box),(P768L6643S3O0.localLedger,P768L6643S3O0.packet,P768L6643S3O0.box),(P768L6695S0O0.localLedger,P768L6695S0O0.packet,P768L6695S0O0.box),(P768L6870S5O0.localLedger,P768L6870S5O0.packet,P768L6870S5O0.box),(P768L6941S0O0.localLedger,P768L6941S0O0.packet,P768L6941S0O0.box)]
private theorem batchOK_Part0768Block0009 : CropRoute.batchPackets batchRows_Part0768Block0009 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L6283S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6283S0O0
namespace FifthStrict.CloudRoute.Crop.P768L6283S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6283S1O0
namespace FifthStrict.CloudRoute.Crop.P768L6513S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6513S0O0
namespace FifthStrict.CloudRoute.Crop.P768L6516S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6516S1O0
namespace FifthStrict.CloudRoute.Crop.P768L6545S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6545S2O0
namespace FifthStrict.CloudRoute.Crop.P768L6545S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6545S3O0
namespace FifthStrict.CloudRoute.Crop.P768L6553S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6553S0O0
namespace FifthStrict.CloudRoute.Crop.P768L6553S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6553S2O0
namespace FifthStrict.CloudRoute.Crop.P768L6553S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6553S3O0
namespace FifthStrict.CloudRoute.Crop.P768L6643S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6643S0O0
namespace FifthStrict.CloudRoute.Crop.P768L6643S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6643S1O0
namespace FifthStrict.CloudRoute.Crop.P768L6643S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6643S2O0
namespace FifthStrict.CloudRoute.Crop.P768L6643S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6643S3O0
namespace FifthStrict.CloudRoute.Crop.P768L6695S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6695S0O0
namespace FifthStrict.CloudRoute.Crop.P768L6870S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6870S5O0
namespace FifthStrict.CloudRoute.Crop.P768L6941S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0009 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0009 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L6941S0O0
