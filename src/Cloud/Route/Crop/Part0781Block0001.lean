import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P781L131S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,10,1,8,4,5,2,2,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,4,9,10,1,4,0] [10,0,0],.corner [1,72057594037927936,4,9,10,1,4,0] [0],.corner [1,72057594037927936,6,9,10,1,8,4,5,2,2,5,1,1,8,1,0,0] [10,0,0],.corner [1,72057594037927936,6,2,9,10,1,8,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,2,9,6,10,1,8,4,2,2,5,1,1,10,1,0,0] [0]],[0,1,2,3,4,5,-9,-2152720621883098,-6,-19037877553598949,-8,-8159090380113836,-3,10611356628042660,-2,427991383997720636]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L131S1O0
namespace FifthStrict.CloudRoute.Crop.P781L131S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,6,10,1,4,0] [0],.corner [1,72057594037927936,5,9,10,1,8,4,0] [0],.land 781 131 2 0],[0,1,2,-9,-3578280680443729,-7,9056496016550159]⟩
def localLedger : Ledger := fun key => if key = (781,131,2,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9056496016550159,12916323731298582),(-10878787173485114,-5439393586742557),(-3578280680443729,0)] else (none)
end FifthStrict.CloudRoute.Crop.P781L131S2O0
namespace FifthStrict.CloudRoute.Crop.P781L131S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,10,1,4,0] [0],.corner [1,72057594037927936,5,9,10,1,8,4,0] [10,0,6,9,0,5,0,0,0],.corner [1,72057594037927936,4,9,10,1,4,0] [10,0,0],.corner [1,72057594037927936,5,9,10,1,8,4,0] [0],.corner [1,72057594037927936,6,2,9,10,1,8,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,2,9,6,10,1,8,4,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,2,9,10,1,7,8,4,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,9,10,1,4,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0]],[0,1,2,3,4,5,6,-7,10763603109415485,-9,-2152720621883098,-8,-8159090380113836,3,-6,-13598483966856393,7,-5,9149062643003162,-3,10611356628042660,7,-5,9687242798473936,8,-1,17685594380071100,-2,435065621749749076,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L131S3O0
namespace FifthStrict.CloudRoute.Crop.P781L131S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,10,1,8,4,5,2,2,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,2,9,10,1,8,4,5,2,2,6,1,1,1,1,0,0] [10,0,6,8,0,0,0]],[0,1,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L131S4O0
namespace FifthStrict.CloudRoute.Crop.P781L131S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,9,6,10,1,4,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,2,9,10,1,8,0] [0],.land 781 131 5 0],[0,1,2,-9,-3318891356305698,-7,9059747255193150]⟩
def localLedger : Ledger := fun key => if key = (781,131,5,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9059747255193150,12916323731298582),(-5439393586742557,0),(-3318891356305698,0)] else (none)
end FifthStrict.CloudRoute.Crop.P781L131S5O0
namespace FifthStrict.CloudRoute.Crop.P781L131S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [4,9703651732563968,5,9,10,1,8,4,0,31720892894245120,5,2,10,1,8,4,0,29542309166560256,5,2,9,1,8,4,0,1090740244558592,5,2,9,10,1,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L131S6O0
namespace FifthStrict.CloudRoute.Crop.P781L131S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,39039037398713856,4,0,2,1,4,0,574667376429056,5,2,10,1,8,4,0,32443889262785024,5,2,9,10,1,4,0] [10,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L131S7O0
namespace FifthStrict.CloudRoute.Crop.P781L131S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,8,4,2,0] [10,0,6,12,1,0,5,2,0,0,0,0,0],.corner [1,72057594037927936,4,9,1,8,4,0] [0],.corner [1,72057594037927936,6,2,9,10,1,8,4,2,0,3,1,1,9,1,0,0] [0],.corner [3,34558398621339392,4,0,2,1,4,0,5927484300849664,4,9,1,8,4,0,31571711115738880,4,2,9,1,4,0] [10,0,1,0,0],.corner [1,72057594037927936,5,9,1,8,4,2,0] [0],.corner [1,72057594037927936,4,9,1,4,2,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,2,9,1,11,8,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,3,-9,-2152720621883098,-8,-8159090380113836,4,-6,-13598483966856393,5,-5,9149062643003162,4,-3,17685594380071100,5,-5,9687242798473936,6,-1,17685594380071100,-2,435065621749749076,7,-3,21222713256085320]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L131S8O0
namespace FifthStrict.CloudRoute.Crop.P781L139S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,6,10,1,4,0] [0],.corner [1,72057594037927936,5,9,10,1,7,8,0] [0],.land 781 139 0 0,.corner [1,72057594037927936,6,9,10,1,7,8,4,2,0,3,1,1,10,1,0,0] [0]],[0,1,2,-9,-2196267187688039,3,-7,12665868107669374,-7,9017276509267196]⟩
def localLedger : Ledger := fun key => if key = (781,139,0,0) then some [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(9017276509267196,12665868107669374),(-10878787173485114,-5439393586742557),(-2196267187688039,0)] else (none)
end FifthStrict.CloudRoute.Crop.P781L139S0O0
namespace FifthStrict.CloudRoute.Crop.P781L139S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,10,1,7,4,0] [0],.land 781 139 1 0],[0,1,-9,-3578280680443729]⟩
def localLedger : Ledger := fun key => if key = (781,139,1,0) then some [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-3578280680443729,0)] else (none)
end FifthStrict.CloudRoute.Crop.P781L139S1O0
namespace FifthStrict.CloudRoute.Crop.P781L139S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,10,1,7,8,4,2,0,3,1,1,10,1,0,0] [0],.land 781 139 2 0],[0,1,-9,-3578280680443729]⟩
def localLedger : Ledger := fun key => if key = (781,139,2,0) then some [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-3578280680443729,0)] else (none)
end FifthStrict.CloudRoute.Crop.P781L139S2O0
namespace FifthStrict.CloudRoute.Crop.P781L139S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,10,1,7,4,0] [0],.land 781 139 3 0,.corner [1,72057594037927936,6,9,10,1,7,8,4,2,0,3,1,1,10,1,0,0] [0]],[0,1,-9,-3011570761765518,2,-7,12073114412778035]⟩
def localLedger : Ledger := fun key => if key = (781,139,3,0) then some [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12073114412778035),(-10878787173485114,-5439393586742557),(-3011570761765518,0)] else (none)
end FifthStrict.CloudRoute.Crop.P781L139S3O0
namespace FifthStrict.CloudRoute.Crop.P781L139S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,9,10,1,4,0] [0],.land 781 139 4 0],[0,1,-9,-3318891356305698]⟩
def localLedger : Ledger := fun key => if key = (781,139,4,0) then some [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-3318891356305698,0)] else (none)
end FifthStrict.CloudRoute.Crop.P781L139S4O0
namespace FifthStrict.CloudRoute.Crop.P781L139S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,9,10,1,4,0] [0],.land 781 139 5 0],[0,1,-9,-3318891356305698]⟩
def localLedger : Ledger := fun key => if key = (781,139,5,0) then some [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-3318891356305698,0)] else (none)
end FifthStrict.CloudRoute.Crop.P781L139S5O0
namespace FifthStrict.CloudRoute.Crop.P781L139S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,9,10,1,8,0] [0],.land 781 139 6 0,.corner [1,72057594037927936,7,2,9,10,1,7,8,4,2,3,6,1,1,7,1,0,0] [0]],[0,1,-9,-3318891356305698,2,-7,12719830598692498]⟩
def localLedger : Ledger := fun key => if key = (781,139,6,0) then some [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12719830598692498),(-5439393586742557,0),(-3318891356305698,0)] else (none)
end FifthStrict.CloudRoute.Crop.P781L139S6O0
namespace FifthStrict.CloudRoute.Crop.P781L139S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,9,10,1,7,4,2,2,5,1,1,1,1,0,0] [0],.land 781 139 7 0,.corner [1,72057594037927936,5,2,10,1,7,8,0] [0]],[0,1,-9,-2752182158203428,2,-7,11774878119118216]⟩
def localLedger : Ledger := fun key => if key = (781,139,7,0) then some [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)] else (none)
end FifthStrict.CloudRoute.Crop.P781L139S7O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0781Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P781L131S1O0.localLedger,P781L131S1O0.packet,P781L131S1O0.box),(P781L131S2O0.localLedger,P781L131S2O0.packet,P781L131S2O0.box),(P781L131S3O0.localLedger,P781L131S3O0.packet,P781L131S3O0.box),(P781L131S4O0.localLedger,P781L131S4O0.packet,P781L131S4O0.box),(P781L131S5O0.localLedger,P781L131S5O0.packet,P781L131S5O0.box),(P781L131S6O0.localLedger,P781L131S6O0.packet,P781L131S6O0.box),(P781L131S7O0.localLedger,P781L131S7O0.packet,P781L131S7O0.box),(P781L131S8O0.localLedger,P781L131S8O0.packet,P781L131S8O0.box),(P781L139S0O0.localLedger,P781L139S0O0.packet,P781L139S0O0.box),(P781L139S1O0.localLedger,P781L139S1O0.packet,P781L139S1O0.box),(P781L139S2O0.localLedger,P781L139S2O0.packet,P781L139S2O0.box),(P781L139S3O0.localLedger,P781L139S3O0.packet,P781L139S3O0.box),(P781L139S4O0.localLedger,P781L139S4O0.packet,P781L139S4O0.box),(P781L139S5O0.localLedger,P781L139S5O0.packet,P781L139S5O0.box),(P781L139S6O0.localLedger,P781L139S6O0.packet,P781L139S6O0.box),(P781L139S7O0.localLedger,P781L139S7O0.packet,P781L139S7O0.box)]
private theorem batchOK_Part0781Block0001 : CropRoute.batchPackets batchRows_Part0781Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P781L131S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L131S1O0
namespace FifthStrict.CloudRoute.Crop.P781L131S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L131S2O0
namespace FifthStrict.CloudRoute.Crop.P781L131S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L131S3O0
namespace FifthStrict.CloudRoute.Crop.P781L131S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L131S4O0
namespace FifthStrict.CloudRoute.Crop.P781L131S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L131S5O0
namespace FifthStrict.CloudRoute.Crop.P781L131S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L131S6O0
namespace FifthStrict.CloudRoute.Crop.P781L131S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L131S7O0
namespace FifthStrict.CloudRoute.Crop.P781L131S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L131S8O0
namespace FifthStrict.CloudRoute.Crop.P781L139S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L139S0O0
namespace FifthStrict.CloudRoute.Crop.P781L139S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L139S1O0
namespace FifthStrict.CloudRoute.Crop.P781L139S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L139S2O0
namespace FifthStrict.CloudRoute.Crop.P781L139S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L139S3O0
namespace FifthStrict.CloudRoute.Crop.P781L139S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L139S4O0
namespace FifthStrict.CloudRoute.Crop.P781L139S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L139S5O0
namespace FifthStrict.CloudRoute.Crop.P781L139S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L139S6O0
namespace FifthStrict.CloudRoute.Crop.P781L139S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L139S7O0
