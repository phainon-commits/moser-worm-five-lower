import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L2670S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,1,11,4,5,2,2,2,6,1,1,11,1,0,0] [0],.corner [1,72057594037927936,7,0,9,10,1,4,5,2,2,0,3,1,1,9,1,0,0] [0],.land 527 2670 6 0,.corner [1,72057594037927936,5,9,1,11,4,5,0] [0]],[0,1,2,-9,434018741561128,-6,-15849904397309030,3,-4,-16814808183520532]⟩
def localLedger : Ledger := fun key => if key = (527,2670,6,0) then some [(0,4716158501352293),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16814808183520532),(12916323731298582,13992684042240130),(-15849904397309030,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(434018741561128,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2670S6O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,9,10,1,8,5,4,2,0,3,1,1,9,1,0,0] [0],.land 527 2670 7 0,.corner [1,72057594037927936,7,2,9,1,11,8,5,4,2,0,3,1,1,9,1,0,0] [0],.corner [4,37727509308052480,5,0,7,1,8,5,0,17152501253832192,5,0,7,1,4,5,0,16358256096618496,5,2,0,7,1,5,0,819327379424768,5,2,0,7,1,4,0] [0]],[0,1,-9,1025669955263687,2,-7,17030235890111965,3,-5,13383463025383305]⟩
def localLedger : Ledger := fun key => if key = (527,2670,7,0) then some [(0,4716158501352293),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,13383463025383305),(-13598483966856393,-10878787173485114),(15069044353181679,17030235890111965),(-5439393586742557,-2719696793371279),(1025669955263687,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2670S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 2670 10 0,.corner [1,72057594037927936,6,2,0,1,11,4,5,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,2,0,1,11,8,4,5,2,0,3,1,1,0,1,0,0] [0],.corner [4,37727509308052480,5,0,7,1,8,5,0,17152501253832192,5,0,7,1,4,5,0,16358256096618496,5,2,0,7,1,5,0,819327379424768,5,2,0,7,1,4,0] [0]],[0,1,-9,8026709410939086,2,-7,17089752580483532,3,-5,13381836685485868]⟩
def localLedger : Ledger := fun key => if key = (527,2670,10,0) then some [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13381836685485868),(-16318180760227671,-13598483966856393),(15069044353181679,17089752580483532),(-5439393586742557,-2719696793371279),(4305441243766194,8026709410939086)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2670S10O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,1,11,4,5,9,2,2,5,1,1,4,1,0,0] [0],.land 527 2670 11 0,.corner [1,72057594037927936,4,0,1,4,5,0] [0]],[0,1,0,-9,7128519427591658,-6,-15849904397309030,2,-4,-16814808183520532]⟩
def localLedger : Ledger := fun key => if key = (527,2670,11,0) then some [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16814808183520532),(12916323731298582,13992684042240130),(-15849904397309030,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,7128519427591658)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2670S11O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 2670 12 0,.corner [1,72057594037927936,7,2,0,7,1,11,4,5,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,5,2,0,1,4,5,0] [0],.corner [4,37727509308052480,5,0,7,1,8,5,0,17152501253832192,5,0,7,1,4,5,0,16358256096618496,5,2,0,7,1,5,0,819327379424768,5,2,0,7,1,4,0] [0]],[0,1,-9,6475005328255657,2,-7,17052185353831858,3,-5,13381836685485868]⟩
def localLedger : Ledger := fun key => if key = (527,2670,12,0) then some [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13381836685485868),(-16318180760227671,-13598483966856393),(15069044353181679,17052185353831858),(-2719696793371279,0),(4305441243766194,6475005328255657)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2670S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,1,11,4,5,2,2,2,5,1,1,4,1,0,0] [0],.land 527 2670 13 0,.corner [1,72057594037927936,4,0,1,4,5,0] [0]],[0,1,0,-9,5744982637298006,0,-8,-307378240615410,-6,-15849904397309030,2,-4,-16814808183520532]⟩
def localLedger : Ledger := fun key => if key = (527,2670,13,0) then some [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16814808183520532),(12916323731298582,13992684042240130),(-15849904397309030,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-307378240615410),(4305441243766194,5744982637298006)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2670S13O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 2670 14 0,.corner [1,72057594037927936,9,2,0,7,1,11,5,4,12,9,2,0,4,1,1,0,1,0,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,2,0,1,11,8,5,4,2,0,3,1,1,0,1,0,0] [0],.corner [4,37727509308052480,5,0,7,1,8,5,0,17152501253832192,5,0,7,1,4,5,0,16358256096618496,5,2,0,7,1,5,0,819327379424768,5,2,0,7,1,4,0] [0]],[0,1,-9,8537857880582472,2,-7,17030235890111965,3,-5,13383463025383305]⟩
def localLedger : Ledger := fun key => if key = (527,2670,14,0) then some [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13383463025383305),(-13598483966856393,-10878787173485114),(15069044353181679,17030235890111965),(-5439393586742557,-2719696793371279),(4305441243766194,8537857880582472)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2670S14O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 2670 16 0,.corner [1,72057594037927936,5,2,0,1,11,5,0] [0],.corner [1,72057594037927936,7,2,0,1,11,8,5,4,2,0,3,1,1,0,1,0,0] [0],.corner [4,37727509308052480,5,0,7,1,8,5,0,17152501253832192,5,0,7,1,4,5,0,16358256096618496,5,2,0,7,1,5,0,819327379424768,5,2,0,7,1,4,0] [0]],[0,1,-9,6988406318288669,2,-7,17030235890111965,3,-5,13383463025383305]⟩
def localLedger : Ledger := fun key => if key = (527,2670,16,0) then some [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13383463025383305),(-13598483966856393,-10878787173485114),(15069044353181679,17030235890111965),(-2719696793371279,0),(4305441243766194,6988406318288669)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2670S16O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 2670 17 0,.corner [1,72057594037927936,6,0,1,11,4,5,2,2,2,5,1,1,4,1,0,0] [0]],[0,1,-9,7425147395752550]⟩
def localLedger : Ledger := fun key => if key = (527,2670,17,0) then some [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,7425147395752550)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2670S17O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313919300246262037,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6996342021120065,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,10,1,11,4,5,2,1,5,1,1,7,1,0,0] [0],.corner [3,60914066102034432,5,0,2,7,1,5,0,3041097558192896,5,0,2,3,1,5,0,8102430377700608,5,0,7,1,4,5,0] [0],.land 527 2713 0 0],[0,1,2,-9,112824898440826,-7,10923588982578194]⟩
def localLedger : Ledger := fun key => if key = (527,2713,0,0) then some [(0,2358079250676146),(313919300246262037,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6996342021120065,7534522176590839),(-13598483966856393,-10878787173485114),(10923588982578194,12916323731298582),(-2719696793371279,0),(112824898440826,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2713S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313919300246262037,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6996342021120065,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,17059430954085632,5,0,2,7,1,5,0,40205324612897024,7,7,1,4,5,12,0,2,0,14792838470945280,7,5,0,2,7,10,1,4,0] [0],.land 527 2713 1 0],[0,1,-7,10923563041844341]⟩
def localLedger : Ledger := fun key => if key = (527,2713,1,0) then some [(0,2358079250676146),(313919300246262037,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6996342021120065,7534522176590839),(-13598483966856393,-10878787173485114),(10923563041844341,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2713S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,4,5,2,3,6,1,1,1,1,0,0] [0],.land 527 2713 2 0],[0,1,-7,9922004998697625]⟩
def localLedger : Ledger := fun key => if key = (527,2713,2,0) then some [(0,2358079250676146),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(9922004998697625,12916323731298582),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2713S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,2,7,1,11,4,5,12,9,1,2,0] [0],.land 527 2713 3 0],[0,1,-7,9922000675241983]⟩
def localLedger : Ledger := fun key => if key = (527,2713,3,0) then some [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(9922000675241983,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2713S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,60914066102034432,5,0,2,7,1,5,0,3041097558192896,5,0,2,3,1,5,0,8102430377700608,5,0,7,1,4,5,0] [0],.land 527 2713 4 0,.corner [1,72057594037927936,5,0,2,1,8,5,0] [0]],[0,1,-9,830768574909899,2,-7,15076440344633733]⟩
def localLedger : Ledger := fun key => if key = (527,2713,4,0) then some [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(12916323731298582,15076440344633733),(-5439393586742557,0),(830768574909899,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2713S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.land 527 2713 5 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,1,4,0] [0]],[0,1,-9,368166026945806,2,-7,15444094762661870]⟩
def localLedger : Ledger := fun key => if key = (527,2713,5,0) then some [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(12916323731298582,15444094762661870),(-5439393586742557,0),(368166026945806,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2713S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2713 6 0,.corner [1,72057594037927936,5,0,9,2,1,5,0] [0]],[0,1,-7,15076435300602150]⟩
def localLedger : Ledger := fun key => if key = (527,2713,6,0) then some [(0,2358079250676146),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(12916323731298582,15076435300602150),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2713S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0038 : List (Ledger × CropRoute.Packet × Box) := [(P527L2670S6O0.localLedger,P527L2670S6O0.packet,P527L2670S6O0.box),(P527L2670S7O0.localLedger,P527L2670S7O0.packet,P527L2670S7O0.box),(P527L2670S10O0.localLedger,P527L2670S10O0.packet,P527L2670S10O0.box),(P527L2670S11O0.localLedger,P527L2670S11O0.packet,P527L2670S11O0.box),(P527L2670S12O0.localLedger,P527L2670S12O0.packet,P527L2670S12O0.box),(P527L2670S13O0.localLedger,P527L2670S13O0.packet,P527L2670S13O0.box),(P527L2670S14O0.localLedger,P527L2670S14O0.packet,P527L2670S14O0.box),(P527L2670S16O0.localLedger,P527L2670S16O0.packet,P527L2670S16O0.box),(P527L2670S17O0.localLedger,P527L2670S17O0.packet,P527L2670S17O0.box),(P527L2713S0O0.localLedger,P527L2713S0O0.packet,P527L2713S0O0.box),(P527L2713S1O0.localLedger,P527L2713S1O0.packet,P527L2713S1O0.box),(P527L2713S2O0.localLedger,P527L2713S2O0.packet,P527L2713S2O0.box),(P527L2713S3O0.localLedger,P527L2713S3O0.packet,P527L2713S3O0.box),(P527L2713S4O0.localLedger,P527L2713S4O0.packet,P527L2713S4O0.box),(P527L2713S5O0.localLedger,P527L2713S5O0.packet,P527L2713S5O0.box),(P527L2713S6O0.localLedger,P527L2713S6O0.packet,P527L2713S6O0.box)]
private theorem batchOK_Part0527Block0038 : CropRoute.batchPackets batchRows_Part0527Block0038 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L2670S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2670S6O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2670S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2670S10O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2670S11O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2670S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2670S13O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2670S14O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2670S16O0
namespace FifthStrict.CloudRoute.Crop.P527L2670S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2670S17O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2713S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2713S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2713S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2713S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2713S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2713S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2713S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0038 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0038 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2713S6O0
