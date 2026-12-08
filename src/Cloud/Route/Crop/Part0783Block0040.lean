import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P783L4890S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,10,1,7,8,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,9,2,10,1,8,0] [0],.corner [1,72057594037927936,5,9,2,1,8,4,0] [0],.corner [1,72057594037927936,6,9,2,10,1,8,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,9,2,10,1,7,8,4,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,7,8,4,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,9,2,1,7,8,0] [0],.corner [1,72057594037927936,6,9,2,10,1,7,8,1,4,0] [0]],[0,1,2,2,3,2,-9,2152720621883097,4,-7,15069044353181679,-4,-19037877553598949,-5,10225422953944710,5,-6,-13598483966856393,-5,9687242798473936,6,-1,17685594380071100,-3,3537118876014220,0,1,7,5,0,7,-9,2152720621883097,8,-7,15069044353181679,-4,-19037877553598949,-5,10225422953944710,5,-6,-13598483966856393,-5,9687242798473936,6,-1,17685594380071100,-3,3537118876014220,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L4890S8O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,9997815494797056,5,9,1,7,8,4,0,30355051134924800,5,9,2,1,8,4,0,31704727408206080,5,9,2,1,7,4,0] [0],.corner [1,72057594037927936,5,9,2,1,8,4,0] [0],.corner [1,72057594037927936,7,9,2,1,7,8,4,12,2,2,5,1,1,7,1,0,0] [0],.land 783 4890 9 0],[0,1,2,-2,435065621749749076,3,2,-7,14304989581135855,2,-6,-13646245541624581,-5,9569306134312060,-4,-18888230864316771]⟩
def localLedger : Ledger := fun key => if key = (783,4890,9,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-18888230864316771,-16318180760227671),(9569306134312060,10763603109415485),(-16318180760227671,-13646245541624581),(12916323731298582,14304989581135855),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4890S9O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,5,2,6,10,1,4,8,2,5,7,1,1,4,1,0,2,0,3,1,1,9,1,0,0] [0],.land 783 4890 11 0],[0,1,-7,8681883717241720]⟩
def localLedger : Ledger := fun key => if key = (783,4890,11,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8681883717241720,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4890S11O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,6,1,11,4,8,12,2,3,7,1,1,11,1,0,0] [0],.land 783 4890 12 0],[0,1,-7,8681890923001124]⟩
def localLedger : Ledger := fun key => if key = (783,4890,12,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8681890923001124,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4890S12O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,10,1,4,8,2,0,3,1,1,2,1,0,0] [0],.land 783 4890 13 0,.corner [1,72057594037927936,6,9,2,10,1,7,8,2,1,4,1,1,10,1,0,0] [0]],[0,1,-9,150781956676244,2,-7,16316254660739037]⟩
def localLedger : Ledger := fun key => if key = (783,4890,13,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16316254660739037),(-8159090380113836,-5439393586742557),(150781956676244,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4890S13O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 4890 14 0,.corner [1,72057594037927936,6,9,2,1,7,8,5,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,16316251057859335]⟩
def localLedger : Ledger := fun key => if key = (783,4890,14,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16316251057859335),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4890S14O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 4890 17 0,.corner [1,72057594037927936,7,9,2,10,1,7,8,12,1,4,0] [0]],[0,1,-7,16931167506948920]⟩
def localLedger : Ledger := fun key => if key = (783,4890,17,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16931167506948920),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4890S17O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 4890 18 0,.corner [1,72057594037927936,6,9,2,1,7,8,12,1,3,0] [0]],[0,1,-7,16931163183493277]⟩
def localLedger : Ledger := fun key => if key = (783,4890,18,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16931163183493277),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4890S18O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 4890 23 0,.corner [1,72057594037927936,6,9,2,10,1,7,8,2,1,4,1,1,10,1,0,0] [0]],[0,1,-7,16352763361334293]⟩
def localLedger : Ledger := fun key => if key = (783,4890,23,0) then some [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16352763361334293),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4890S23O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 4890 24 0,.corner [1,72057594037927936,5,9,2,1,7,8,0] [0]],[0,1,-7,16352759758454591]⟩
def localLedger : Ledger := fun key => if key = (783,4890,24,0) then some [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16352759758454591),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4890S24O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S29O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,7,4,0] [0],.corner [1,72057594037927936,7,9,2,1,7,8,4,12,2,2,6,1,1,7,1,0,0] [0],.land 783 4890 29 0,.corner [1,72057594037927936,6,9,2,1,7,8,12,2,2,5,1,1,7,1,0,0] [0]],[0,1,2,3,-7,13936886964872802,1,-6,-13242144392532060,-5,9438462513906109,-4,-19270391917176624]⟩
def localLedger : Ledger := fun key => if key = (783,4890,29,0) then some [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-19270391917176624,-16318180760227671),(9438462513906109,10763603109415485),(-16318180760227671,-13242144392532060),(12916323731298582,13936886964872802),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4890S29O0
namespace FifthStrict.CloudRoute.Crop.P783L4903S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-10878787173485114,-8159090380113836),(10225422953944710,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,9,2,1,8,0] [0],.corner [1,72057594037927936,8,9,2,10,1,7,4,8,12,2,0,4,1,1,2,1,0,0] [0]],[0,1,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L4903S0O0
namespace FifthStrict.CloudRoute.Crop.P783L4903S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 4903 1 0,.corner [1,72057594037927936,6,9,2,1,7,8,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,16130058558320971]⟩
def localLedger : Ledger := fun key => if key = (783,4903,1,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16130058558320971),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4903S1O0
namespace FifthStrict.CloudRoute.Crop.P783L4948S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(424454265121706416,431528502873734856),(0,7074237752028440),(-19037877553598949,-16318180760227671),(13992684042240130,14530864197710904),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,5,9,0,1,4,0] [0],.land 783 4948 0 0],[0,1,-6,-20428301248442776]⟩
def localLedger : Ledger := fun key => if key = (783,4948,0,0) then some [(16506554754733027,17685594380071100),(424454265121706416,431528502873734856),(0,7074237752028440),(-19037877553598949,-16318180760227671),(13992684042240130,14530864197710904),(-20428301248442776,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4948S0O0
namespace FifthStrict.CloudRoute.Crop.P783L4948S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(424454265121706416,431528502873734856),(0,7074237752028440),(-19037877553598949,-16318180760227671),(13454503886769356,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,0,2,1,4,0] [0],.corner [1,72057594037927936,5,9,2,1,4,5,0] [0],.corner [1,72057594037927936,7,9,6,10,1,8,4,5,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,8,4,5,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,2,6,10,1,4,1,5,0] [0],.corner [1,72057594037927936,6,9,10,1,8,4,5,2,2,5,1,1,8,1,0,0] [0]],[0,1,2,3,-7,15069044353181679,-6,-19037877553598949,-3,3537118876014220,0,1,4,5,0,-9,2152720621883097,-7,15069044353181679,-6,-19037877553598949,-3,3537118876014220,-2,427991383997720636]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L4948S1O0
namespace FifthStrict.CloudRoute.Crop.P783L4948S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(424454265121706416,431528502873734856),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13454503886769356),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,0,6,1,8,0] [0],.corner [1,72057594037927936,7,9,0,2,10,1,8,5,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,9,0,10,1,4,0] [0],.corner [1,72057594037927936,8,9,2,6,10,1,4,8,5,2,3,7,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,2,10,1,8,5,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,8,9,2,6,10,1,8,4,5,2,3,7,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,8,4,5,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,4,5,0] [0],.corner [2,10662213877517056,5,9,2,10,1,4,0,61395380160410880,5,9,2,6,1,4,0] [0],.corner [1,72057594037927936,6,9,2,1,8,4,5,2,2,5,1,1,8,1,0,0] [6,1,0,8,0,0,0]],[0,1,-7,15069044353181679,2,-6,-19037877553598949,3,4,-7,15069044353181679,5,6,-7,15069044353181679,-6,-19037877553598949,-3,3537118876014220,2,2,-6,-19037877553598949,7,8,9,-7,15069044353181679,-6,-19037877553598949,-3,3537118876014220,-2,427991383997720636]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L4948S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0783Block0040 : List (Ledger × CropRoute.Packet × Box) := [(P783L4890S8O0.localLedger,P783L4890S8O0.packet,P783L4890S8O0.box),(P783L4890S9O0.localLedger,P783L4890S9O0.packet,P783L4890S9O0.box),(P783L4890S11O0.localLedger,P783L4890S11O0.packet,P783L4890S11O0.box),(P783L4890S12O0.localLedger,P783L4890S12O0.packet,P783L4890S12O0.box),(P783L4890S13O0.localLedger,P783L4890S13O0.packet,P783L4890S13O0.box),(P783L4890S14O0.localLedger,P783L4890S14O0.packet,P783L4890S14O0.box),(P783L4890S17O0.localLedger,P783L4890S17O0.packet,P783L4890S17O0.box),(P783L4890S18O0.localLedger,P783L4890S18O0.packet,P783L4890S18O0.box),(P783L4890S23O0.localLedger,P783L4890S23O0.packet,P783L4890S23O0.box),(P783L4890S24O0.localLedger,P783L4890S24O0.packet,P783L4890S24O0.box),(P783L4890S29O0.localLedger,P783L4890S29O0.packet,P783L4890S29O0.box),(P783L4903S0O0.localLedger,P783L4903S0O0.packet,P783L4903S0O0.box),(P783L4903S1O0.localLedger,P783L4903S1O0.packet,P783L4903S1O0.box),(P783L4948S0O0.localLedger,P783L4948S0O0.packet,P783L4948S0O0.box),(P783L4948S1O0.localLedger,P783L4948S1O0.packet,P783L4948S1O0.box),(P783L4948S2O0.localLedger,P783L4948S2O0.packet,P783L4948S2O0.box)]
private theorem batchOK_Part0783Block0040 : CropRoute.batchPackets batchRows_Part0783Block0040 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P783L4890S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4890S8O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4890S9O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4890S11O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4890S12O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4890S13O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4890S14O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4890S17O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4890S18O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4890S23O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4890S24O0
namespace FifthStrict.CloudRoute.Crop.P783L4890S29O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4890S29O0
namespace FifthStrict.CloudRoute.Crop.P783L4903S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4903S0O0
namespace FifthStrict.CloudRoute.Crop.P783L4903S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4903S1O0
namespace FifthStrict.CloudRoute.Crop.P783L4948S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4948S0O0
namespace FifthStrict.CloudRoute.Crop.P783L4948S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4948S1O0
namespace FifthStrict.CloudRoute.Crop.P783L4948S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0040 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0040 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4948S2O0
