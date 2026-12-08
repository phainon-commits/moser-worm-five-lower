import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L4397S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17096074567402063),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(13992684042240130,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,10,1,4,5,12,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,1,4,5,12,0] [10,0,0],.corner [1,72057594037927936,5,9,7,1,4,5,0] [0],.corner [1,72057594037927936,7,9,10,1,8,4,5,12,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,8,9,0,2,1,8,4,5,12,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,4,9,1,4,12,0] [0]],[0,1,-7,16145404664123228,2,3,4,-9,3229080932824645,-7,16145404664123228,-6,-14958332363542032,5,-5,14261774119975517,5,-5,14530864197710904,5,-4,-14958332363542032,5,-3,8842797190035550]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L4397S1O0
namespace FifthStrict.CloudRoute.Crop.P527L4397S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,5,0] [0],.corner [1,72057594037927936,6,9,1,11,4,5,12,2,2,5,1,1,4,1,0,0] [0]],[0,1,-3,8842797190035550]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L4397S3O0
namespace FifthStrict.CloudRoute.Crop.P527L4397S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 4397 4 0,.corner [1,72057594037927936,7,9,2,1,8,4,5,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,3,0,1,4,0] [0]],[0,1,-7,16848743707432695,2,-5,14522329696273054]⟩
def localLedger : Ledger := fun key => if key = (527,4397,4,0) then some [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(12916323731298582,14522329696273054),(-13598483966856393,-10878787173485114),(15069044353181679,16848743707432695),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L4397S4O0
namespace FifthStrict.CloudRoute.Crop.P527L4398S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(309055761791742483,309497901651244261),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(16145404664123228,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,8,5,12,0] [0],.corner [1,72057594037927936,6,9,1,8,5,4,12,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,8,4,0] [0],.corner [1,72057594037927936,5,9,1,8,4,12,0] [0],.corner [1,72057594037927936,7,9,10,1,8,5,4,12,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,1,8,5,4,12,2,2,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,9,1,8,5,4,12,2,2,5,1,1,5,1,0,0] [5,10,0,9,0,12,6,0,0,0,0]],[0,1,2,3,-5,13992684042240130,4,-6,-9518938776799475,-4,-14958332363542032,-8,-6799241983428197,0,-7,16414494741858615,0,-7,16683584819594002,5,-3,8842797190035550,6,-1,16506554754733027]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L4398S0O0
namespace FifthStrict.CloudRoute.Crop.P527L4398S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,1,8,5,4,12,0] [6,0,0],.corner [1,72057594037927936,6,9,1,8,5,4,12,2,2,5,1,1,5,1,0,0] [0],.land 527 4398 2 0,.corner [1,72057594037927936,5,9,1,8,4,12,0] [0]],[0,1,2,-8,-7391064153772610,1,-7,16478098899251984,1,-6,-6546369728238939,3,-5,14519981339283358,-4,-13044857185239677]⟩
def localLedger : Ledger := fun key => if key = (527,4398,2,0) then some [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13044857185239677,-10878787173485114),(12916323731298582,14519981339283358),(-8159090380113836,-6546369728238939),(15069044353181679,16478098899251984),(-7391064153772610,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L4398S2O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(13992684042240130,14530864197710904),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,0,10,1,4,5,6,2,2,6,1,1,1,1,0,0] [0],.land 527 4407 0 0],[0,1,-6,-18841884860983457]⟩
def localLedger : Ledger := fun key => if key = (527,4407,0,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(13992684042240130,14530864197710904),(-18841884860983457,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L4407S0O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(13454503886769356,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,0,2,1,4,0] [0],.corner [1,72057594037927936,7,9,2,10,1,4,5,6,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,9,2,7,10,1,4,5,2,4,6,1,1,4,1,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,4,5,6,2,2,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,7,9,2,7,10,1,4,5,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,8,4,5,2,0,3,1,1,10,1,0,0] [0]],[0,1,2,3,0,-9,2152720621883097,-7,15069044353181679,-6,-19037877553598949,-3,3537118876014220,0,1,4,5,0,-9,2152720621883097,-7,15069044353181679,-6,-19037877553598949,-3,3537118876014220,-2,314803579965265592]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L4407S1O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13454503886769356),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,0,10,1,4,0] [0],.corner [1,72057594037927936,7,9,2,10,1,4,5,6,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,2,7,10,1,4,1,5,0] [10,0,6,0,0],.corner [1,72057594037927936,6,9,2,1,4,5,6,2,2,5,1,1,4,1,0,0] [5,0,1,6,0,0,0],.corner [1,72057594037927936,7,9,2,7,10,1,4,5,2,2,5,1,1,10,1,0,0] [10,0,0],.corner [1,72057594037927936,6,9,10,1,8,4,5,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,0,2,1,4,0] [0]],[0,1,2,3,-7,15069044353181679,-6,-19037877553598949,-3,3537118876014220,0,1,4,5,6,-9,2152720621883097,-7,15069044353181679,-6,-19037877553598949,-3,3537118876014220,-2,314803579965265592]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L4407S2O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(13992684042240130,14530864197710904),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,0,2,10,1,4,5,6,2,3,7,1,1,1,1,0,0] [0],.land 527 4407 3 0],[0,1,-6,-21031143006499426]⟩
def localLedger : Ledger := fun key => if key = (527,4407,3,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(13992684042240130,14530864197710904),(-21031143006499426,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L4407S3O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(13454503886769356,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,7,1,4,0] [0],.corner [1,72057594037927936,6,9,10,1,4,5,6,2,2,5,1,1,4,1,0,0] [0],.land 527 4407 4 0,.corner [1,72057594037927936,8,9,2,10,1,8,4,5,6,2,3,7,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,9,2,10,1,4,0] [0],.corner [1,72057594037927936,5,9,2,1,4,6,0] [0],.corner [1,72057594037927936,5,9,2,10,1,4,0] [10,0,12,0,0]],[0,1,2,-9,1885595915025094,3,-7,17066882941287774,-7,13716918188705100,4,5,6,-6,-19037877553598949,-3,3537118876014220,6,-2,314803579965265592,-5,13963489908015665]⟩
def localLedger : Ledger := fun key => if key = (527,4407,4,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(13454503886769356,13963489908015665),(-21757574346970227,-16318180760227671),(13716918188705100,17066882941287774),(-8159090380113836,-5439393586742557),(1885595915025094,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L4407S4O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13454503886769356),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,7,1,4,0] [0],.corner [1,72057594037927936,7,9,2,10,1,4,5,6,2,2,6,1,1,1,1,0,0] [0],.land 527 4407 5 0,.corner [1,72057594037927936,7,9,2,10,1,8,5,6,2,2,5,1,1,1,1,0,0] [0]],[0,1,2,-9,1712064655335135,3,-7,16595410103497612,-7,13284375186669868]⟩
def localLedger : Ledger := fun key => if key = (527,4407,5,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13454503886769356),(-21757574346970227,-16318180760227671),(13284375186669868,16595410103497612),(-8159090380113836,-5439393586742557),(1712064655335135,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L4407S5O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,10,1,4,5,6,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,1,4,5,6,0] [0],.corner [1,72057594037927936,6,9,1,11,4,5,6,2,2,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,4,5,6,2,2,5,1,1,4,1,0,0] [0],.land 527 4407 13 0,.corner [1,72057594037927936,3,0,1,4,0] [0],.corner [1,72057594037927936,6,9,10,1,4,5,6,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,9,1,4,5,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,4,9,1,4,5,0] [10,0,2,6,12,0,0,0,0]],[0,1,-7,15069044353181679,2,-3,10611356628042660,0,1,-7,15069044353181679,2,-3,10611356628042660,-2,314803579965265592,3,4,-9,1583686845797162,-6,-18673891227395312,5,-5,14465895629774429,6,0,7,-7,15069044353181679,0,1,-7,15069044353181679,-5,13454503886769356,7,-5,13992684042240130,8,-1,17685594380071100,-6,-19037877553598949,1,-3,10611356628042660,6,9,8,-1,17685594380071100,-6,-19037877553598949,1,-3,10611356628042660,-2,314803579965265592,-4,-13245580098615788]⟩
def localLedger : Ledger := fun key => if key = (527,4407,13,0) then some [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-13245580098615788),(12916323731298582,14465895629774429),(-18673891227395312,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(1583686845797162,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L4407S13O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,4,5,6,0] [10,0,5,0,6,0,0],.corner [1,72057594037927936,5,9,7,1,4,5,0] [0],.corner [1,72057594037927936,6,9,10,1,8,4,5,1,5,0] [0],.corner [1,72057594037927936,7,9,2,1,11,8,4,5,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,9,1,4,5,6,0] [0],.corner [1,72057594037927936,6,9,7,10,1,4,5,1,4,0] [0],.corner [1,72057594037927936,5,9,10,1,4,5,0] [0],.corner [1,72057594037927936,6,9,2,1,11,4,5,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,9,1,4,5,0] [10,0,5,0,6,0,0],.corner [1,72057594037927936,6,9,10,1,4,5,6,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,9,1,4,5,0] [0],.corner [1,72057594037927936,4,9,1,4,5,0] [10,0,0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,9,1,11,4,5,0] [0],.corner [1,72057594037927936,7,9,2,7,1,11,4,5,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,9,1,8,4,5,0] [0],.corner [1,72057594037927936,6,9,7,1,11,4,5,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,4,9,1,4,5,0] [10,0,5,0,1,0,0]],[0,1,2,3,-9,2152720621883097,-7,15069044353181679,-6,-19037877553598949,4,5,6,7,-9,2152720621883097,-7,15069044353181679,-6,-19037877553598949,-5,13454503886769356,8,-4,-13598483966856393,9,5,10,-7,15069044353181679,-6,-19037877553598949,11,-5,14530864197710904,10,-4,-13598483966856393,-5,13992684042240130,12,-1,17685594380071100,13,-3,10611356628042660,10,6,14,-9,2152720621883097,15,-7,15069044353181679,-6,-19037877553598949,10,6,16,-9,2152720621883097,15,-7,15069044353181679,-6,-19037877553598949,-5,13454503886769356,11,-4,-13598483966856393,17,-5,13992684042240130,12,-1,17685594380071100,13,-3,10611356628042660,-2,321877817717294032]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L4407S14O0
namespace FifthStrict.CloudRoute.Crop.P527L4411S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-13598483966856393),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 4411 0 0,.corner [1,72057594037927936,8,9,0,10,1,8,5,4,12,2,3,7,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,9,0,10,1,8,5,4,12,2,3,7,1,1,8,1,0,0] [6,0,0]],[0,1,-7,16304551786891337,2,-6,-7137210294008572]⟩
def localLedger : Ledger := fun key => if key = (527,4411,0,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-13598483966856393),(13992684042240130,14530864197710904),(-10878787173485114,-7137210294008572),(12916323731298582,16304551786891337),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L4411S0O0
namespace FifthStrict.CloudRoute.Crop.P527L4411S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-13598483966856393),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,9,0,2,7,10,1,8,4,12,2,2,7,1,1,7,1,2,1,4,1,1,10,1,0,0,0] [0],.corner [1,72057594037927936,6,9,10,1,8,5,4,2,0,3,1,1,10,1,0,0] [0],.land 527 4411 1 0,.corner [1,72057594037927936,9,9,0,2,10,1,8,5,4,12,2,3,8,1,1,1,1,2,2,5,1,1,5,1,0,0,0] [0],.corner [1,72057594037927936,9,9,0,2,10,1,8,5,4,12,2,2,6,1,1,10,1,0,2,2,5,1,1,9,1,0,0] [0]],[0,1,2,-9,1541234834845657,3,-7,16430396771998876,-7,13411314006054903,4,-6,-5981320016527362]⟩
def localLedger : Ledger := fun key => if key = (527,4411,1,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-13598483966856393),(13454503886769356,13992684042240130),(-10878787173485114,-5981320016527362),(13411314006054903,16430396771998876),(-8159090380113836,-5439393586742557),(1541234834845657,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L4411S1O0
namespace FifthStrict.CloudRoute.Crop.P527L4411S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,13454503886769356),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,9,0,2,7,10,1,8,4,12,2,2,7,1,1,7,1,2,1,4,1,1,10,1,0,0,0] [0],.corner [1,72057594037927936,7,9,10,1,8,5,4,12,2,0,3,1,1,10,1,0,0] [0],.land 527 4411 2 0,.corner [1,72057594037927936,9,9,0,2,10,1,8,5,4,12,2,3,8,1,1,1,1,2,2,5,1,1,5,1,0,0,0] [0],.corner [1,72057594037927936,9,9,0,2,10,1,8,5,4,12,2,2,6,1,1,10,1,0,2,2,5,1,1,9,1,0,0] [0]],[0,1,2,-9,1409494097393935,3,-7,16164956771689480,-7,13073562048400625,4,-6,-5620027563476834]⟩
def localLedger : Ledger := fun key => if key = (527,4411,2,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,13454503886769356),(-10878787173485114,-5620027563476834),(13073562048400625,16164956771689480),(-8159090380113836,-5439393586742557),(1409494097393935,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L4411S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0053 : List (Ledger × CropRoute.Packet × Box) := [(P527L4397S1O0.localLedger,P527L4397S1O0.packet,P527L4397S1O0.box),(P527L4397S3O0.localLedger,P527L4397S3O0.packet,P527L4397S3O0.box),(P527L4397S4O0.localLedger,P527L4397S4O0.packet,P527L4397S4O0.box),(P527L4398S0O0.localLedger,P527L4398S0O0.packet,P527L4398S0O0.box),(P527L4398S2O0.localLedger,P527L4398S2O0.packet,P527L4398S2O0.box),(P527L4407S0O0.localLedger,P527L4407S0O0.packet,P527L4407S0O0.box),(P527L4407S1O0.localLedger,P527L4407S1O0.packet,P527L4407S1O0.box),(P527L4407S2O0.localLedger,P527L4407S2O0.packet,P527L4407S2O0.box),(P527L4407S3O0.localLedger,P527L4407S3O0.packet,P527L4407S3O0.box),(P527L4407S4O0.localLedger,P527L4407S4O0.packet,P527L4407S4O0.box),(P527L4407S5O0.localLedger,P527L4407S5O0.packet,P527L4407S5O0.box),(P527L4407S13O0.localLedger,P527L4407S13O0.packet,P527L4407S13O0.box),(P527L4407S14O0.localLedger,P527L4407S14O0.packet,P527L4407S14O0.box),(P527L4411S0O0.localLedger,P527L4411S0O0.packet,P527L4411S0O0.box),(P527L4411S1O0.localLedger,P527L4411S1O0.packet,P527L4411S1O0.box),(P527L4411S2O0.localLedger,P527L4411S2O0.packet,P527L4411S2O0.box)]
private theorem batchOK_Part0527Block0053 : CropRoute.batchPackets batchRows_Part0527Block0053 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L4397S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4397S1O0
namespace FifthStrict.CloudRoute.Crop.P527L4397S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4397S3O0
namespace FifthStrict.CloudRoute.Crop.P527L4397S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4397S4O0
namespace FifthStrict.CloudRoute.Crop.P527L4398S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4398S0O0
namespace FifthStrict.CloudRoute.Crop.P527L4398S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4398S2O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4407S0O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4407S1O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4407S2O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4407S3O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4407S4O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4407S5O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4407S13O0
namespace FifthStrict.CloudRoute.Crop.P527L4407S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4407S14O0
namespace FifthStrict.CloudRoute.Crop.P527L4411S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4411S0O0
namespace FifthStrict.CloudRoute.Crop.P527L4411S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4411S1O0
namespace FifthStrict.CloudRoute.Crop.P527L4411S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0053 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0053 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L4411S2O0
