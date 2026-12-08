import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L598S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(14530864197710904,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,10,1,5,4,0] [0],.corner [1,72057594037927936,9,9,2,7,10,1,8,5,4,12,2,2,6,1,1,10,1,0,2,2,5,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,9,10,1,5,12,0] [0],.corner [1,72057594037927936,8,9,7,10,1,8,5,4,12,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,5,4,12,2,2,6,1,1,1,1,0,0] [12,0,10,0,2,0,1,0,0],.land 527 598 0 0],[0,1,-3,3537118876014220,0,-1,4716158501352293,2,3,-3,3537118876014220,4,-1,4716158501352293,5,-8,-9320785257082770,-4,-21234065117645575]⟩
def localLedger : Ledger := fun key => if key = (527,598,0,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21234065117645575,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(14530864197710904,15069044353181679),(-9320785257082770,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L598S0O0
namespace FifthStrict.CloudRoute.Crop.P527L598S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,9,2,7,10,1,8,5,4,12,2,2,6,1,1,10,1,0,2,2,5,1,1,9,1,0,0] [0],.corner [1,72057594037927936,9,9,2,7,10,1,8,5,4,12,2,3,8,1,1,1,1,2,2,5,1,1,5,1,0,0,0] [0],.land 527 598 1 0],[0,1,2,-8,-9324814717741371,-4,-20983652007996848]⟩
def localLedger : Ledger := fun key => if key = (527,598,1,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-20983652007996848,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-9324814717741371,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L598S1O0
namespace FifthStrict.CloudRoute.Crop.P527L598S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,7,10,1,5,4,12,2,2,6,1,1,10,1,0,0] [0],.corner [1,72057594037927936,8,9,2,7,10,1,5,4,12,2,3,7,1,1,1,1,0,0] [0],.land 527 598 2 0],[0,1,2,-8,-9271051826253733,-4,-20720102798955008]⟩
def localLedger : Ledger := fun key => if key = (527,598,2,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-20720102798955008,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-9271051826253733,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L598S2O0
namespace FifthStrict.CloudRoute.Crop.P527L598S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,7,1,5,0] [0],.corner [1,72057594037927936,7,9,2,7,1,5,4,12,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,7,1,5,4,12,2,2,6,1,1,1,1,0,0] [9,0,0],.corner [1,72057594037927936,7,9,2,7,1,8,5,12,2,2,5,1,1,1,1,0,0] [9,0,2,0,10,5,0,0,0],.corner [1,72057594037927936,8,9,2,7,1,8,5,4,12,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,9,2,7,1,11,5,4,12,2,3,7,1,1,11,1,0,0] [10,1,0,5,0,0,0],.corner [1,72057594037927936,7,9,2,7,1,11,5,12,2,2,5,1,1,1,1,0,0] [10,2,0,12,4,0,0,0,0],.corner [1,72057594037927936,8,9,2,7,1,8,5,4,12,2,3,7,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,9,2,7,1,11,5,4,12,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,0,7,1,5,0] [0]],[0,1,2,3,-7,14530864197710904,4,-6,-8159090380113836,-7,13992684042240130,-2,308613621932240706,0,5,6,7,8,9,-4,-19037877553598949,-8,-8159090380113836,-7,14530864197710904,4,-6,-8159090380113836,-7,13992684042240130,-2,308613621932240706,-3,3537118876014220,7,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L598S3O0
namespace FifthStrict.CloudRoute.Crop.P527L598S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,7,1,11,5,4,2,0,3,1,1,7,1,0,0] [0],.land 527 598 8 0,.corner [1,72057594037927936,9,0,2,7,1,11,5,4,12,9,2,2,7,1,1,1,1,2,2,5,1,1,5,1,0,0,0] [0],.corner [1,72057594037927936,5,0,7,1,11,5,0] [0],.corner [1,72057594037927936,7,0,2,7,1,11,5,4,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,7,1,11,5,0] [10,0,0]],[0,1,2,-9,5821310364358621,3,-8,-2820579947040168,3,-7,13347616534077257,4,-6,-7423046196310403,5,-5,10563100692277130,-4,-18937346761564904]⟩
def localLedger : Ledger := fun key => if key = (527,598,8,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-18937346761564904,-16318180760227671),(8610882487532388,10563100692277130),(-10878787173485114,-7423046196310403),(12916323731298582,13347616534077257),(-5439393586742557,-2820579947040168),(4305441243766194,5821310364358621)] else (none)
end FifthStrict.CloudRoute.Crop.P527L598S8O0
namespace FifthStrict.CloudRoute.Crop.P527L600S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 600 0 0,.corner [1,72057594037927936,8,9,0,7,10,1,8,4,12,2,2,6,1,1,10,1,0,0] [0]],[0,1,-5,12007261698162713]⟩
def localLedger : Ledger := fun key => if key = (527,600,0,0) then some [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12007261698162713),(-8159090380113836,-6799241983428197),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L600S0O0
namespace FifthStrict.CloudRoute.Crop.P527L600S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 600 6 0,.corner [1,72057594037927936,8,2,7,1,11,5,4,9,0,2,2,6,1,1,11,1,0,0] [0]],[0,1,-9,8116429762427591]⟩
def localLedger : Ledger := fun key => if key = (527,600,6,0) then some [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8116429762427591)] else (none)
end FifthStrict.CloudRoute.Crop.P527L600S6O0
namespace FifthStrict.CloudRoute.Crop.P527L608S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,1,11,4,5,0] [0],.corner [2,50927056497739008,5,0,2,1,4,5,0,21130537540188928,4,0,7,1,5,0] [0]],[0,1,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L608S2O0
namespace FifthStrict.CloudRoute.Crop.P527L615S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,0,7,10,1,4,5,12,2,2,6,1,1,10,1,0,0] [2,9,0,12,0,5,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L615S0O0
namespace FifthStrict.CloudRoute.Crop.P527L615S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,10,1,4,5,6,1,5,0] [0],.corner [1,72057594037927936,5,0,9,10,1,4,0] [0],.land 527 615 1 0,.corner [1,72057594037927936,5,0,7,1,4,5,0] [0],.corner [1,72057594037927936,6,0,7,10,1,4,5,1,4,0] [0]],[0,1,2,-9,98530833511522,-6,-15763541209126753,3,-5,11413601518738376,4,-4,-5863661494678472]⟩
def localLedger : Ledger := fun key => if key = (527,615,1,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5863661494678472),(8610882487532388,11413601518738376),(-15763541209126753,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(98530833511522,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L615S1O0
namespace FifthStrict.CloudRoute.Crop.P527L615S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,7,1,11,4,5,6,2,2,6,1,1,1,1,0,0] [0],.land 527 615 2 0,.corner [1,72057594037927936,5,0,7,1,4,5,0] [0]],[0,1,-6,-15763534003367349,2,-5,11413595754130853,2,-4,-5863675185621339]⟩
def localLedger : Ledger := fun key => if key = (527,615,2,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-5863675185621339),(8610882487532388,11413595754130853),(-15763534003367349,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L615S2O0
namespace FifthStrict.CloudRoute.Crop.P527L620S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(14530864197710904,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,3,10,1,8,5,12,2,1,5,1,1,3,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,8,5,12,2,0,4,1,1,2,1,0,0] [0],.land 527 620 0 0],[0,1,2,-9,100380551950475,-5,5406324195110730]⟩
def localLedger : Ledger := fun key => if key = (527,620,0,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(5406324195110730,8610882487532388),(-10878787173485114,-5439393586742557),(14530864197710904,15069044353181679),(-10878787173485114,-5439393586742557),(100380551950475,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L620S0O0
namespace FifthStrict.CloudRoute.Crop.P527L620S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,8,5,12,2,0,3,1,1,2,1,0,0] [0],.land 527 620 1 0],[0,1,-5,4743113305345045]⟩
def localLedger : Ledger := fun key => if key = (527,620,1,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4743113305345045,8610882487532388),(-10878787173485114,-5439393586742557),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L620S1O0
namespace FifthStrict.CloudRoute.Crop.P527L620S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(14530864197710904,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,10,1,5,12,2,1,4,1,1,10,1,0,0] [2,0,9,0,12,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L620S4O0
namespace FifthStrict.CloudRoute.Crop.P527L620S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,3,10,1,8,5,12,2,1,5,1,1,3,1,0,0] [0],.land 527 620 5 0],[0,1,-5,4916737519331313]⟩
def localLedger : Ledger := fun key => if key = (527,620,5,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4916737519331313,8610882487532388),(-10878787173485114,-5439393586742557),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L620S5O0
namespace FifthStrict.CloudRoute.Crop.P527L620S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,3,10,1,8,5,12,2,1,5,1,1,3,1,0,0] [0],.land 527 620 6 0],[0,1,-5,4324295113246218]⟩
def localLedger : Ledger := fun key => if key = (527,620,6,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-10878787173485114,-5439393586742557),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L620S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0007 : List (Ledger × CropRoute.Packet × Box) := [(P527L598S0O0.localLedger,P527L598S0O0.packet,P527L598S0O0.box),(P527L598S1O0.localLedger,P527L598S1O0.packet,P527L598S1O0.box),(P527L598S2O0.localLedger,P527L598S2O0.packet,P527L598S2O0.box),(P527L598S3O0.localLedger,P527L598S3O0.packet,P527L598S3O0.box),(P527L598S8O0.localLedger,P527L598S8O0.packet,P527L598S8O0.box),(P527L600S0O0.localLedger,P527L600S0O0.packet,P527L600S0O0.box),(P527L600S6O0.localLedger,P527L600S6O0.packet,P527L600S6O0.box),(P527L608S2O0.localLedger,P527L608S2O0.packet,P527L608S2O0.box),(P527L615S0O0.localLedger,P527L615S0O0.packet,P527L615S0O0.box),(P527L615S1O0.localLedger,P527L615S1O0.packet,P527L615S1O0.box),(P527L615S2O0.localLedger,P527L615S2O0.packet,P527L615S2O0.box),(P527L620S0O0.localLedger,P527L620S0O0.packet,P527L620S0O0.box),(P527L620S1O0.localLedger,P527L620S1O0.packet,P527L620S1O0.box),(P527L620S4O0.localLedger,P527L620S4O0.packet,P527L620S4O0.box),(P527L620S5O0.localLedger,P527L620S5O0.packet,P527L620S5O0.box),(P527L620S6O0.localLedger,P527L620S6O0.packet,P527L620S6O0.box)]
private theorem batchOK_Part0527Block0007 : CropRoute.batchPackets batchRows_Part0527Block0007 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L598S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L598S0O0
namespace FifthStrict.CloudRoute.Crop.P527L598S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L598S1O0
namespace FifthStrict.CloudRoute.Crop.P527L598S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L598S2O0
namespace FifthStrict.CloudRoute.Crop.P527L598S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L598S3O0
namespace FifthStrict.CloudRoute.Crop.P527L598S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L598S8O0
namespace FifthStrict.CloudRoute.Crop.P527L600S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L600S0O0
namespace FifthStrict.CloudRoute.Crop.P527L600S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L600S6O0
namespace FifthStrict.CloudRoute.Crop.P527L608S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L608S2O0
namespace FifthStrict.CloudRoute.Crop.P527L615S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L615S0O0
namespace FifthStrict.CloudRoute.Crop.P527L615S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L615S1O0
namespace FifthStrict.CloudRoute.Crop.P527L615S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L615S2O0
namespace FifthStrict.CloudRoute.Crop.P527L620S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L620S0O0
namespace FifthStrict.CloudRoute.Crop.P527L620S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L620S1O0
namespace FifthStrict.CloudRoute.Crop.P527L620S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L620S4O0
namespace FifthStrict.CloudRoute.Crop.P527L620S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L620S5O0
namespace FifthStrict.CloudRoute.Crop.P527L620S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0007 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0007 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L620S6O0
