import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L656S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,70123481672230400,5,9,1,11,5,12,0,1934112365697536,5,9,10,1,4,5,0] [0],.corner [2,68102439339298304,5,9,1,11,5,12,0,3955154698629632,4,9,1,5,12,0] [0],.corner [1,72057594037927936,7,9,10,1,8,4,5,12,0] [0],.land 527 656 10 0,.corner [1,72057594037927936,9,9,0,2,7,1,11,4,5,12,1,8,0] [0],.corner [2,70117957509373696,5,9,1,11,5,12,0,1939636528554240,5,9,10,1,4,5,0] [0]],[0,1,2,3,4,-9,3685674598021917,-9,2847995699843779,-8,-5896569477299654,1,-7,16446473541804678,-6,-12915853195209515,5,-5,11118286439940856,5,-4,-13015454083992500]⟩
def localLedger : Ledger := fun key => if key = (527,656,10,0) then some [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-13598483966856393,-13015454083992500),(10763603109415485,11118286439940856),(-12915853195209515,-12238635570170754),(16145404664123228,16446473541804678),(-5896569477299654,-5439393586742557),(2847995699843779,3685674598021917)] else (none)
end FifthStrict.CloudRoute.Crop.P527L656S10O0
namespace FifthStrict.CloudRoute.Crop.P527L668S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16998104958570491,-16318180760227671),(16145404664123228,16683584819594002),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,0,10,1,5,0] [0],.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,5,2,9,10,1,5,0] [0],.corner [1,72057594037927936,6,2,0,10,1,11,5,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,2,10,1,5,6,0] [0],.corner [1,72057594037927936,4,2,10,1,5,0] [0],.corner [1,72057594037927936,6,2,10,1,5,6,9,1,1,0] [0],.corner [1,72057594037927936,7,2,0,10,1,4,5,6,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,2,9,10,1,5,6,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,2,10,1,11,5,0] [0],.corner [1,72057594037927936,5,0,10,1,5,6,0] [0],.corner [1,72057594037927936,6,2,10,1,11,5,6,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,8,2,0,10,1,11,4,5,6,2,3,7,1,1,11,1,0,0] [0]],[0,1,1,2,3,-9,2152720621883097,2,3,-9,2152720621883097,-1,2358079250676146,-6,-16658142859399081,-2,310382181370247816,-3,3537118876014220,1,1,4,1,1,5,4,6,7,-5,11839963420357033,4,7,-5,11839963420357033,-8,-4079545190056918,-3,1768559438007110,-4,-20397725950284588,-6,-16488161809813376,-2,310824321229749594,1,-7,16414494741858615,-9,2152720621883097,4,-1,7074237752028440,-6,-16658142859399081,-2,310382181370247816,1,1,8,1,1,9,4,10,-5,11839963420357033,11,-8,-4079545190056918,11,12,-5,11839963420357033,11,-8,-4079545190056918,-3,5305678314021330,-4,-20397725950284588,-6,-16488161809813376,-2,310824321229749594,1,-7,16414494741858615,-9,2152720621883097,8,11,-9,2152720621883097,-1,7074237752028440,-6,-16658142859399081,-2,310382181370247816,-3,3537118876014220,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L668S0O0
namespace FifthStrict.CloudRoute.Crop.P527L668S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16998104958570491,-16318180760227671),(16145404664123228,16683584819594002),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,10,1,5,6,0] [0],.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,6,2,9,10,1,5,6,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,2,10,1,11,5,6,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,4,2,1,5,6,0] [0]],[0,1,1,2,3,-9,2152720621883097,4,-1,2358079250676146,-6,-16658142859399081,-2,310382181370247816,-3,3537118876014220,4,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L668S1O0
namespace FifthStrict.CloudRoute.Crop.P527L668S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(16145404664123228,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 668 2 0,.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,5,0,1,4,5,6,0] [0]],[0,1,-7,16616523699126665,2,-5,12618811616458846]⟩
def localLedger : Ledger := fun key => if key = (527,668,2,0) then some [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12618811616458846),(-19037877553598949,-16318180760227671),(16145404664123228,16616523699126665),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L668S2O0
namespace FifthStrict.CloudRoute.Crop.P527L668S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(16145404664123228,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,1,11,5,6,0] [0],.land 527 668 3 0,.corner [1,72057594037927936,6,2,0,1,11,5,6,2,2,5,1,1,11,1,0,0] [0],.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,5,2,1,11,5,9,0] [0],.corner [1,72057594037927936,6,2,1,11,5,6,9,1,1,0] [0]],[0,1,2,3,4,-6,-17678029156913310,-1,2358079250676146,0,-3,3537118876014220,5,-1,4716158501352293,-9,7164796823310053,3,-7,16616620976878616,-5,8887706146547896]⟩
def localLedger : Ledger := fun key => if key = (527,668,3,0) then some [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8887706146547896,12916323731298582),(-19037877553598949,-16318180760227671),(16145404664123228,16616620976878616),(-5439393586742557,-2719696793371279),(4305441243766194,7164796823310053)] else (none)
end FifthStrict.CloudRoute.Crop.P527L668S3O0
namespace FifthStrict.CloudRoute.Crop.P527L668S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(16145404664123228,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 668 4 0,.corner [1,72057594037927936,5,0,1,11,5,6,0] [0],.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,5,0,1,4,5,6,0] [0]],[0,1,-9,7164702427861864,2,-7,16616523699126665,3,-5,12618811616458846]⟩
def localLedger : Ledger := fun key => if key = (527,668,4,0) then some [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12618811616458846),(-19037877553598949,-16318180760227671),(16145404664123228,16616523699126665),(-5439393586742557,-2719696793371279),(4305441243766194,7164702427861864)] else (none)
end FifthStrict.CloudRoute.Crop.P527L668S4O0
namespace FifthStrict.CloudRoute.Crop.P527L668S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(16145404664123228,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,6,2,0,1,11,5,6,2,2,5,1,1,11,1,0,0] [0],.corner [1,72057594037927936,5,2,1,11,5,6,0] [0],.corner [1,72057594037927936,6,2,0,10,1,11,5,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,2,0,1,11,5,0] [0],.corner [1,72057594037927936,6,2,10,1,11,5,6,1,3,0] [0],.corner [1,72057594037927936,5,2,1,11,5,6,0] [2,0,10,0,0]],[0,1,0,0,0,2,3,4,-9,6458161865649291,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,2358079250676146,-6,-17678029156913310,0,-7,16683584819594002,0,1,0,0,0,2,4,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,2358079250676146,-6,-17678029156913310,0,-7,16683584819594002,-3,3537118876014220,0,0,0,0,2,1,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,0,0,0,2,5,2,-9,6458161865649291,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,7074237752028440,-6,-17678029156913310,0,-7,16683584819594002,6,-3,3537118876014220,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L668S5O0
namespace FifthStrict.CloudRoute.Crop.P527L668S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-19037877553598949,-16318180760227671),(16145404664123228,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,0,1,4,5,0] [0],.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,8,2,0,10,1,11,4,5,6,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,2,0,1,11,4,5,9,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,4,2,0,1,4,0] [0],.corner [1,72057594037927936,6,2,0,1,11,5,6,2,0,3,1,1,0,1,0,0] [10,9,12,0,0,0,0]],[0,1,0,1,1,1,2,3,-9,6458161865649291,4,-5,15069044353181679,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,7074237752028440,-6,-17678029156913310,1,-7,16683584819594002,5,-3,3537118876014220,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L668S6O0
namespace FifthStrict.CloudRoute.Crop.P527L682S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 682 0 0,.corner [4,62598511677908736,4,9,7,1,5,0,725174870411264,5,9,2,1,4,5,0,1818415058555904,5,9,2,10,1,5,0,6915492431052032,5,9,2,10,1,4,0] [0],.corner [1,72057594037927936,5,9,2,7,1,5,0] [0]],[0,1,-7,11534665482481499,2,-5,8264281136754313]⟩
def localLedger : Ledger := fun key => if key = (527,682,0,0) then some [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8264281136754313),(-21757574346970227,-16318180760227671),(8610882487532388,11534665482481499),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L682S0O0
namespace FifthStrict.CloudRoute.Crop.P527L682S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-8159090380113836),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 682 1 0,.corner [1,72057594037927936,4,9,2,1,5,0] [2,0,4,0,0]],[0,1,-7,15212742327788056]⟩
def localLedger : Ledger := fun key => if key = (527,682,1,0) then some [(0,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15212742327788056),(-10878787173485114,-8159090380113836),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L682S1O0
namespace FifthStrict.CloudRoute.Crop.P527L682S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [4,43296960831052800,4,9,7,1,5,0,10263639547187968,5,2,3,1,5,12,0,9955589292536832,5,9,2,1,5,12,0,8541404367150336,5,9,2,3,1,5,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L682S2O0
namespace FifthStrict.CloudRoute.Crop.P527L682S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-8159090380113836),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 682 3 0,.corner [1,72057594037927936,6,9,2,1,8,5,12,2,2,5,1,1,8,1,0,0] [2,0,6,4,5,0,0,0,0]],[0,1,-7,15279098004409763]⟩
def localLedger : Ledger := fun key => if key = (527,682,3,0) then some [(0,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15279098004409763),(-10878787173485114,-8159090380113836),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L682S3O0
namespace FifthStrict.CloudRoute.Crop.P527L682S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-8159090380113836),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 682 4 0,.corner [1,72057594037927936,5,9,2,1,5,12,0] [0]],[0,1,-7,15279098004409763]⟩
def localLedger : Ledger := fun key => if key = (527,682,4,0) then some [(0,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15279098004409763),(-10878787173485114,-8159090380113836),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L682S4O0
namespace FifthStrict.CloudRoute.Crop.P527L815S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313919300246262037,314803579965265592),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(6458161865649291,7534522176590839),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,10,1,5,6,1,1,0] [0],.corner [1,72057594037927936,7,9,2,10,1,11,5,6,2,0,3,1,1,2,1,0,0] [0]],[0,1,-3,5305678314021330]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L815S0O0
namespace FifthStrict.CloudRoute.Crop.P527L815S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [2,29467396409904384,5,2,10,1,5,9,0,42590197628023552,5,2,3,1,5,9,0] [2,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L815S1O0
namespace FifthStrict.CloudRoute.Crop.P527L829S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,7,1,5,0] [0]],[0,0,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L829S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0011 : List (Ledger × CropRoute.Packet × Box) := [(P527L656S10O0.localLedger,P527L656S10O0.packet,P527L656S10O0.box),(P527L668S0O0.localLedger,P527L668S0O0.packet,P527L668S0O0.box),(P527L668S1O0.localLedger,P527L668S1O0.packet,P527L668S1O0.box),(P527L668S2O0.localLedger,P527L668S2O0.packet,P527L668S2O0.box),(P527L668S3O0.localLedger,P527L668S3O0.packet,P527L668S3O0.box),(P527L668S4O0.localLedger,P527L668S4O0.packet,P527L668S4O0.box),(P527L668S5O0.localLedger,P527L668S5O0.packet,P527L668S5O0.box),(P527L668S6O0.localLedger,P527L668S6O0.packet,P527L668S6O0.box),(P527L682S0O0.localLedger,P527L682S0O0.packet,P527L682S0O0.box),(P527L682S1O0.localLedger,P527L682S1O0.packet,P527L682S1O0.box),(P527L682S2O0.localLedger,P527L682S2O0.packet,P527L682S2O0.box),(P527L682S3O0.localLedger,P527L682S3O0.packet,P527L682S3O0.box),(P527L682S4O0.localLedger,P527L682S4O0.packet,P527L682S4O0.box),(P527L815S0O0.localLedger,P527L815S0O0.packet,P527L815S0O0.box),(P527L815S1O0.localLedger,P527L815S1O0.packet,P527L815S1O0.box),(P527L829S0O0.localLedger,P527L829S0O0.packet,P527L829S0O0.box)]
private theorem batchOK_Part0527Block0011 : CropRoute.batchPackets batchRows_Part0527Block0011 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L656S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L656S10O0
namespace FifthStrict.CloudRoute.Crop.P527L668S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L668S0O0
namespace FifthStrict.CloudRoute.Crop.P527L668S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L668S1O0
namespace FifthStrict.CloudRoute.Crop.P527L668S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L668S2O0
namespace FifthStrict.CloudRoute.Crop.P527L668S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L668S3O0
namespace FifthStrict.CloudRoute.Crop.P527L668S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L668S4O0
namespace FifthStrict.CloudRoute.Crop.P527L668S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L668S5O0
namespace FifthStrict.CloudRoute.Crop.P527L668S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L668S6O0
namespace FifthStrict.CloudRoute.Crop.P527L682S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L682S0O0
namespace FifthStrict.CloudRoute.Crop.P527L682S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L682S1O0
namespace FifthStrict.CloudRoute.Crop.P527L682S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L682S2O0
namespace FifthStrict.CloudRoute.Crop.P527L682S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L682S3O0
namespace FifthStrict.CloudRoute.Crop.P527L682S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L682S4O0
namespace FifthStrict.CloudRoute.Crop.P527L815S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L815S0O0
namespace FifthStrict.CloudRoute.Crop.P527L815S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L815S1O0
namespace FifthStrict.CloudRoute.Crop.P527L829S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0011 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0011 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L829S0O0
