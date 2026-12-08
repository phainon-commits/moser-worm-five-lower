import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L555S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,10,1,5,0] [10,0,2,0,12,0,0],.corner [1,72057594037927936,6,9,2,10,1,5,6,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,2,3,1,5,6,0] [0],.corner [1,72057594037927936,7,2,3,10,1,5,6,9,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,2,10,1,5,6,9,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,0,7,1,5,0] [0],.corner [1,72057594037927936,7,2,7,3,10,1,5,9,2,1,5,1,1,3,1,0,0] [0],.corner [1,72057594037927936,6,9,2,3,10,1,5,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,2,3,10,1,11,5,9,2,0,4,1,1,3,1,0,0] [0],.corner [1,72057594037927936,7,9,2,3,10,1,5,6,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,2,10,1,5,6,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,2,7,10,1,5,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,4,9,2,1,5,0] [0],.corner [1,72057594037927936,5,2,1,5,6,9,0] [2,0,5,0,4,6,9,0,10,0,0,0,0],.corner [1,72057594037927936,6,9,2,3,1,5,6,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,2,7,1,5,0] [0],.corner [1,72057594037927936,6,9,2,3,10,1,5,1,5,0] [0],.corner [1,72057594037927936,6,9,2,3,1,5,6,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,2,3,10,1,5,6,2,1,5,1,1,3,1,0,0] [0],.corner [1,72057594037927936,6,9,2,7,10,1,5,1,5,0] [0],.corner [1,72057594037927936,5,9,2,1,5,6,0] [2,0,0]],[0,1,0,-6,-19037877553598949,-4,-19037877553598949,2,3,4,5,6,7,3,8,-3,5305678314021330,-8,-6799241983428197,-7,13723593964504743,-2,309055761791742483,-9,2152720621883097,-5,6458161865649291,9,10,5,11,12,13,-8,-6799241983428197,-7,13723593964504743,-2,309055761791742483,-9,2152720621883097,-5,6458161865649291,-1,2358079250676146,-6,-19037877553598949,14,9,10,5,15,16,17,-8,-6799241983428197,-7,13723593964504743,-2,309055761791742483,-9,2152720621883097,-5,6458161865649291,18,10,5,19,12,20,-8,-6799241983428197,-7,13723593964504743,-2,309055761791742483,-9,2152720621883097,-5,6458161865649291,-1,2358079250676146,-6,-19037877553598949,-4,-19037877553598949,-3,3537118876014220,20,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L555S1O0
namespace FifthStrict.CloudRoute.Crop.P527L555S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,10,1,5,6,2,2,5,1,1,10,1,0,0] [0],.land 527 555 2 0],[0,1,-5,4565535291173916]⟩
def localLedger : Ledger := fun key => if key = (527,555,2,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4565535291173916,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L555S2O0
namespace FifthStrict.CloudRoute.Crop.P527L555S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(13454503886769356,13992684042240130),(-10878787173485114,-8159090380113836),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,10947837610660608,5,9,2,10,1,5,0,61109756427267328,4,9,2,1,5,0] [0],.corner [1,72057594037927936,5,9,2,10,1,5,0] [0]],[0,1,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L555S3O0
namespace FifthStrict.CloudRoute.Crop.P527L555S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,13454503886769356),(-10878787173485114,-8159090380113836),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,10,1,5,0] [0],.corner [2,27226639287140096,5,9,2,10,1,5,0,44830954750787840,5,9,2,3,1,5,0] [2,0,0],.corner [2,9783426524754688,5,9,2,10,1,5,0,62274167513173248,5,9,2,3,1,5,0] [0],.corner [1,72057594037927936,4,9,2,1,5,0] [0]],[0,1,2,-4,-19037877553598949,-3,3537118876014220,3,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L555S4O0
namespace FifthStrict.CloudRoute.Crop.P527L555S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,3,1,5,6,2,2,5,1,1,1,1,0,0] [0],.land 527 555 5 0],[0,1,-5,4528361498985689]⟩
def localLedger : Ledger := fun key => if key = (527,555,5,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4528361498985689,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L555S5O0
namespace FifthStrict.CloudRoute.Crop.P527L555S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,7,1,5,0] [0],.corner [1,72057594037927936,6,9,2,3,1,5,12,2,0,3,1,1,2,1,0,0] [2,0,9,0,10,6,5,4,0,0,0,0,0],.corner [1,72057594037927936,7,9,2,3,1,11,5,6,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,2,7,1,11,5,6,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,3,1,11,5,1,2,0] [0],.corner [1,72057594037927936,6,9,2,7,1,11,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,9,9,2,7,3,1,11,4,5,6,2,0,4,1,1,2,1,0,2,1,4,1,1,4,1,0,0] [0],.corner [1,72057594037927936,6,9,2,3,1,11,5,0] [0],.corner [1,72057594037927936,6,9,2,7,1,11,5,0] [0],.corner [1,72057594037927936,5,2,3,1,5,6,0] [0],.corner [1,72057594037927936,7,9,2,7,3,1,11,5,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,3,1,5,6,2,0,3,1,1,2,1,0,0] [2,0,0],.corner [1,72057594037927936,5,9,2,3,1,5,0] [2,0,9,0,6,10,0,0,0],.corner [1,72057594037927936,5,9,2,7,1,5,0] [0],.corner [1,72057594037927936,6,9,2,3,1,11,5,0] [2,0,10,12,6,4,0,0,0,0,0],.corner [1,72057594037927936,6,9,2,3,1,11,5,2,0,3,1,1,2,1,0,0] [2,0,10,12,0,0,0],.corner [1,72057594037927936,7,9,2,3,1,11,5,12,1,2,0] [0],.corner [1,72057594037927936,7,9,2,7,1,11,5,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,3,1,11,5,0] [2,0,10,12,0,0,0],.corner [1,72057594037927936,6,9,2,3,1,11,5,2,0,3,1,1,2,1,0,0] [2,0,0],.corner [1,72057594037927936,6,9,2,3,1,11,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,9,2,1,5,0] [2,0,9,0,6,4,10,12,0,0,0,0,0],.corner [1,72057594037927936,5,9,2,1,11,5,0] [0]],[0,1,2,3,-5,6458161865649291,4,5,-5,6458161865649291,-6,-19037877553598949,2,6,-5,6458161865649291,7,8,-5,6458161865649291,-6,-19037877553598949,-4,-19037877553598949,9,4,10,-5,6458161865649291,-6,-19037877553598949,11,7,12,13,-1,2358079250676146,7,-9,6458161865649291,-5,6458161865649291,-6,-19037877553598949,-4,-19037877553598949,-7,13454503886769356,-8,-8159090380113836,12,-7,13992684042240130,-2,308613621932240706,0,14,15,16,17,-5,6458161865649291,-6,-19037877553598949,18,16,17,-5,6458161865649291,-6,-19037877553598949,-4,-19037877553598949,19,-7,13454503886769356,-8,-8159090380113836,20,-7,13992684042240130,-2,308613621932240706,-3,3537118876014220,21,22,-3,3537118876014220,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L555S6O0
namespace FifthStrict.CloudRoute.Crop.P527L555S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,7,1,5,0] [0],.corner [1,72057594037927936,6,9,2,3,1,5,12,0] [0],.corner [1,72057594037927936,7,9,2,3,1,11,5,12,1,2,0] [0],.corner [1,72057594037927936,7,9,2,7,1,11,5,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,2,3,1,11,5,12,1,1,0] [0],.corner [1,72057594037927936,6,9,2,3,1,5,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,9,2,7,1,5,0] [0],.corner [1,72057594037927936,7,9,2,3,1,11,5,12,0] [0],.corner [1,72057594037927936,7,9,2,7,1,11,5,12,0] [0],.corner [1,72057594037927936,6,9,2,3,1,5,12,2,0,3,1,1,2,1,0,0] [2,0,9,0,10,0,0],.corner [1,72057594037927936,7,9,2,3,1,11,5,12,0] [2,0,10,0,0],.corner [1,72057594037927936,7,9,2,3,1,11,5,12,2,0,3,1,1,2,1,0,0] [2,0,10,0,0],.corner [1,72057594037927936,5,9,2,1,5,12,0] [0],.corner [2,47369540562447104,7,9,2,3,1,11,5,12,0,24688053475480832,6,9,2,1,11,5,12,0] [0],.corner [1,72057594037927936,7,9,2,3,1,11,5,12,2,0,3,1,1,2,1,0,0] [2,0,0],.corner [1,72057594037927936,7,9,2,3,1,11,5,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,5,12,0] [2,0,9,0,6,10,0,0,0],.corner [1,72057594037927936,6,9,2,1,11,5,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,3,-5,6458161865649291,4,3,-5,6458161865649291,-4,-19037877553598949,-8,-8159090380113836,5,2,6,-5,6458161865649291,4,6,-5,6458161865649291,-4,-19037877553598949,-8,-8159090380113836,-7,13454503886769356,1,7,3,-5,6458161865649291,7,8,-5,6458161865649291,-4,-19037877553598949,-8,-8159090380113836,9,-7,13454503886769356,-6,-13598483966856393,9,-7,13992684042240130,-2,308613621932240706,0,10,2,3,-5,6458161865649291,4,3,-5,6458161865649291,-4,-19037877553598949,-8,-8159090380113836,11,-7,13454503886769356,12,2,3,-5,6458161865649291,13,-4,-19037877553598949,-8,-8159090380113836,14,-7,13454503886769356,-6,-13598483966856393,15,-7,13992684042240130,-2,308613621932240706,-3,3537118876014220,16,17,-3,3537118876014220,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L555S9O0
namespace FifthStrict.CloudRoute.Crop.P527L555S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,7,1,5,0] [0],.corner [1,72057594037927936,6,9,2,3,1,5,12,0] [0],.corner [1,72057594037927936,8,9,0,2,3,1,11,5,12,1,3,0] [0],.corner [1,72057594037927936,5,9,0,7,1,5,0] [0],.corner [1,72057594037927936,8,9,0,2,7,1,11,5,12,1,7,0] [0],.corner [1,72057594037927936,6,9,2,3,1,5,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,0,2,3,1,5,1,5,0] [2,0,9,0,4,0,6,10,12,0,0,0,0],.corner [1,72057594037927936,8,9,0,2,3,1,11,5,12,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,9,0,2,3,1,5,12,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,4,5,0] [0],.corner [1,72057594037927936,7,9,0,2,3,1,5,12,1,5,0] [0],.corner [1,72057594037927936,10,9,0,2,7,3,1,11,4,5,12,1,9,0] [0],.corner [1,72057594037927936,5,9,2,3,1,5,0] [0],.corner [1,72057594037927936,9,9,0,2,7,3,1,11,5,12,2,0,5,1,1,0,1,2,1,4,1,1,2,1,0,0,0] [0],.corner [1,72057594037927936,7,9,2,3,1,11,5,12,0] [0],.corner [1,72057594037927936,7,9,2,3,1,11,5,12,2,0,3,1,1,2,1,0,0] [2,0,0],.corner [1,72057594037927936,9,9,0,2,3,1,11,4,5,12,2,0,4,1,1,0,1,0,2,1,4,1,1,4,1,0,0] [0],.corner [1,72057594037927936,8,9,0,2,3,1,11,5,12,1,7,0] [0],.corner [1,72057594037927936,6,9,0,2,1,5,12,1,3,0] [2,0,9,0,6,10,0,0,0],.corner [1,72057594037927936,7,9,0,2,1,11,5,12,2,0,3,1,1,0,1,0,0] [0]],[0,1,2,3,-5,6458161865649291,-8,-8159090380113836,1,2,4,-5,6458161865649291,-8,-8159090380113836,-6,-13598483966856393,5,2,6,7,-9,6458161865649291,-5,6458161865649291,-8,-8159090380113836,8,-6,-13598483966856393,-7,13454503886769356,9,10,2,11,-5,6458161865649291,-8,-8159090380113836,-6,-13598483966856393,9,8,-6,-13598483966856393,-7,13454503886769356,-4,-13598483966856393,8,-7,13992684042240130,-2,308613621932240706,0,12,2,13,-5,6458161865649291,-8,-8159090380113836,14,7,-8,-8159090380113836,-6,-13598483966856393,15,-7,13454503886769356,16,17,-6,-13598483966856393,7,-7,13454503886769356,-4,-13598483966856393,7,-7,13992684042240130,-2,308613621932240706,-3,3537118876014220,18,19,-3,3537118876014220,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L555S12O0
namespace FifthStrict.CloudRoute.Crop.P527L555S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,3,10,1,5,6,0,2,1,4,1,1,10,1,0,0] [0],.land 527 555 13 0],[0,1,-5,4528471026528627]⟩
def localLedger : Ledger := fun key => if key = (527,555,13,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4528471026528627,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L555S13O0
namespace FifthStrict.CloudRoute.Crop.P527L555S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,3,1,11,5,6,0,2,0,3,1,1,3,1,0,0] [0],.land 527 555 14 0],[0,1,-5,4528471026528627]⟩
def localLedger : Ledger := fun key => if key = (527,555,14,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4528471026528627,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L555S14O0
namespace FifthStrict.CloudRoute.Crop.P527L555S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,3,1,11,5,6,0,2,0,3,1,1,3,1,0,0] [0],.land 527 555 15 0],[0,1,-5,4528471026528627]⟩
def localLedger : Ledger := fun key => if key = (527,555,15,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4528471026528627,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P527L555S15O0
namespace FifthStrict.CloudRoute.Crop.P527L555S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,3,1,11,5,6,1,3,0] [2,0,10,5,0,9,12,6,0,0,0,0,0],.corner [1,72057594037927936,6,0,2,1,11,5,6,1,2,0] [0]],[0,1,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L555S16O0
namespace FifthStrict.CloudRoute.Crop.P527L555S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,7,1,5,0] [0],.corner [3,44195165477781760,6,11,5,0,2,3,1,0,26147489564218112,5,2,1,11,5,0,0,1714938995928064,5,2,3,1,11,5,0] [0],.corner [1,72057594037927936,7,2,3,1,11,5,12,0,1,3,0] [0],.corner [1,72057594037927936,6,2,3,1,11,5,0,1,3,0] [0],.corner [1,72057594037927936,5,0,2,1,11,5,0] [0]],[0,1,2,-6,-13598483966856393,3,-7,13992684042240130,-2,308613621932240706,3,-3,10611356628042660,4,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L555S20O0
namespace FifthStrict.CloudRoute.Crop.P527L555S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,7,1,5,0] [0],.corner [1,72057594037927936,6,0,2,3,1,11,5,0] [2,0,10,9,0,0,0],.corner [1,72057594037927936,7,0,2,3,1,11,5,12,1,4,0] [0],.corner [1,72057594037927936,6,0,2,3,1,11,5,0] [2,0,10,0,0],.corner [1,72057594037927936,6,0,2,3,1,11,5,0] [2,0,0],.corner [1,72057594037927936,6,0,2,3,1,11,5,0] [0],.corner [1,72057594037927936,5,0,2,1,11,5,0] [0]],[0,1,2,-6,-13598483966856393,3,-7,13454503886769356,4,2,-6,-13598483966856393,5,-7,13454503886769356,-4,-13598483966856393,5,-7,13992684042240130,-2,308613621932240706,5,-3,10611356628042660,6,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L555S26O0
namespace FifthStrict.CloudRoute.Crop.P527L560S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(14530864197710904,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,10,1,5,12,0] [0],.corner [1,72057594037927936,6,9,7,10,1,5,12,1,4,0] [0],.corner [1,72057594037927936,7,9,2,10,1,5,4,12,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,5,4,12,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,7,10,1,5,4,12,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,2,10,1,5,12,1,4,0] [0],.corner [1,72057594037927936,6,9,10,1,5,4,12,2,2,5,1,1,5,1,0,0] [0],.land 527 560 0 0],[0,1,-3,3537118876014220,2,3,4,-5,10763603109415485,5,4,-5,10763603109415485,-4,-19037877553598949,-3,3537118876014220,-1,4716158501352293,6,7,-9,218602564184742,-8,-9477466568982900]⟩
def localLedger : Ledger := fun key => if key = (527,560,0,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(14530864197710904,15069044353181679),(-9477466568982900,-5439393586742557),(218602564184742,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L560S0O0
namespace FifthStrict.CloudRoute.Crop.P527L560S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,7,10,1,5,0] [0],.corner [1,72057594037927936,6,9,10,1,5,4,12,2,2,5,1,1,5,1,0,0] [0],.land 527 560 1 0],[0,1,2,-9,17113678584007,-8,-9483290984308986]⟩
def localLedger : Ledger := fun key => if key = (527,560,1,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(13992684042240130,14530864197710904),(-9483290984308986,-5439393586742557),(17113678584007,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L560S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0005 : List (Ledger × CropRoute.Packet × Box) := [(P527L555S1O0.localLedger,P527L555S1O0.packet,P527L555S1O0.box),(P527L555S2O0.localLedger,P527L555S2O0.packet,P527L555S2O0.box),(P527L555S3O0.localLedger,P527L555S3O0.packet,P527L555S3O0.box),(P527L555S4O0.localLedger,P527L555S4O0.packet,P527L555S4O0.box),(P527L555S5O0.localLedger,P527L555S5O0.packet,P527L555S5O0.box),(P527L555S6O0.localLedger,P527L555S6O0.packet,P527L555S6O0.box),(P527L555S9O0.localLedger,P527L555S9O0.packet,P527L555S9O0.box),(P527L555S12O0.localLedger,P527L555S12O0.packet,P527L555S12O0.box),(P527L555S13O0.localLedger,P527L555S13O0.packet,P527L555S13O0.box),(P527L555S14O0.localLedger,P527L555S14O0.packet,P527L555S14O0.box),(P527L555S15O0.localLedger,P527L555S15O0.packet,P527L555S15O0.box),(P527L555S16O0.localLedger,P527L555S16O0.packet,P527L555S16O0.box),(P527L555S20O0.localLedger,P527L555S20O0.packet,P527L555S20O0.box),(P527L555S26O0.localLedger,P527L555S26O0.packet,P527L555S26O0.box),(P527L560S0O0.localLedger,P527L560S0O0.packet,P527L560S0O0.box),(P527L560S1O0.localLedger,P527L560S1O0.packet,P527L560S1O0.box)]
private theorem batchOK_Part0527Block0005 : CropRoute.batchPackets batchRows_Part0527Block0005 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L555S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S1O0
namespace FifthStrict.CloudRoute.Crop.P527L555S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S2O0
namespace FifthStrict.CloudRoute.Crop.P527L555S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S3O0
namespace FifthStrict.CloudRoute.Crop.P527L555S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S4O0
namespace FifthStrict.CloudRoute.Crop.P527L555S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S5O0
namespace FifthStrict.CloudRoute.Crop.P527L555S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S6O0
namespace FifthStrict.CloudRoute.Crop.P527L555S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S9O0
namespace FifthStrict.CloudRoute.Crop.P527L555S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S12O0
namespace FifthStrict.CloudRoute.Crop.P527L555S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S13O0
namespace FifthStrict.CloudRoute.Crop.P527L555S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S14O0
namespace FifthStrict.CloudRoute.Crop.P527L555S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S15O0
namespace FifthStrict.CloudRoute.Crop.P527L555S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S16O0
namespace FifthStrict.CloudRoute.Crop.P527L555S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S20O0
namespace FifthStrict.CloudRoute.Crop.P527L555S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L555S26O0
namespace FifthStrict.CloudRoute.Crop.P527L560S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L560S0O0
namespace FifthStrict.CloudRoute.Crop.P527L560S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0005 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0005 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L560S1O0
