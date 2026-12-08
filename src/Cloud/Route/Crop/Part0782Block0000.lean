import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P782L1152S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,6,7,1,4,5,1,1,0] [0],.land 782 1152 0 0],[0,1,-7,1196788006129316]⟩
def localLedger : Ledger := fun key => if key = (782,1152,0,0) then some [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(1196788006129316,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1152S0O0
namespace FifthStrict.CloudRoute.Crop.P782L1152S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,10,1,8,4,5,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,2,10,1,8,5,1,4,0] [0]],[0,1,-7,12916323731298582,0,1,-7,12916323731298582,-2,360786125353450453]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1152S9O0
namespace FifthStrict.CloudRoute.Crop.P782L1152S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,3,1,8,5,0] [0],.land 782 1152 10 0,.corner [1,72057594037927936,6,9,2,10,1,8,5,1,4,0] [0]],[0,1,2,-7,14389597446327369,-5,3422513058835999]⟩
def localLedger : Ledger := fun key => if key = (782,1152,10,0) then some [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,-5439393586742557),(3422513058835999,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14389597446327369),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1152S10O0
namespace FifthStrict.CloudRoute.Crop.P782L1152S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,10,1,4,5,1,4,0] [0],.corner [1,72057594037927936,6,9,2,10,1,8,5,1,4,0] [0],.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,9,2,3,1,8,5,0] [0]],[0,1,-7,12916323731298582,2,3,0,-5,4305441243766194,2,-1,11790396253380733,-3,3537118876014220,1,-7,12916323731298582,-2,360786125353450453]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1152S11O0
namespace FifthStrict.CloudRoute.Crop.P782L1152S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,10,1,8,4,5,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,2,10,1,8,5,1,4,0] [0]],[0,1,-7,12916323731298582,0,1,-7,12916323731298582,-2,360786125353450453]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1152S12O0
namespace FifthStrict.CloudRoute.Crop.P782L1216S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,7,1,11,4,5,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,2,7,1,11,4,5,2,0,3,1,1,2,1,0,0] [0],.land 782 1216 0 0,.corner [1,72057594037927936,7,9,2,7,1,11,4,5,1,4,0] [0],.corner [1,72057594037927936,8,9,2,7,1,11,8,4,5,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,7,1,4,5,2,2,5,1,1,1,1,0,0] [6,0,9,0,1,0,0],.corner [1,72057594037927936,5,9,2,1,4,5,0] [0]],[0,1,2,3,-9,3743092250679159,4,-7,8227584365838618,-7,7226793736068405,5,-6,-16840403040922804,-6,-19110179062592695,6,-4,-19321647204391741]⟩
def localLedger : Ledger := fun key => if key = (782,1216,0,0) then some [(16506554754733027,17685594380071100),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19321647204391741),(6996342021120065,7534522176590839),(-19110179062592695,-16840403040922804),(7226793736068405,8227584365838618),(-8159090380113836,-5439393586742557),(0,3743092250679159)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1216S0O0
namespace FifthStrict.CloudRoute.Crop.P782L1216S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,5,0] [0],.corner [1,72057594037927936,7,9,2,7,1,11,4,5,2,0,3,1,1,2,1,0,0] [0],.land 782 1216 1 0,.corner [1,72057594037927936,7,9,2,7,1,11,4,5,1,4,0] [0],.corner [1,72057594037927936,7,9,2,1,11,8,4,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,9,2,7,1,11,8,4,5,2,0,4,1,1,2,1,0,0] [0]],[0,1,2,3,-9,3758685514028967,4,-7,8019750809082843,-7,6787327440398009,5,-6,-16464363280676473,-6,-19268529948946684]⟩
def localLedger : Ledger := fun key => if key = (782,1216,1,0) then some [(16506554754733027,17685594380071100),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-19268529948946684,-16464363280676473),(6787327440398009,8019750809082843),(-8159090380113836,-5439393586742557),(0,3758685514028967)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1216S1O0
namespace FifthStrict.CloudRoute.Crop.P782L1216S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,6,10,1,8,4,5,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,6,10,1,4,5,0] [0],.corner [1,72057594037927936,6,9,6,10,1,4,5,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,8,9,2,6,10,1,8,4,5,2,3,7,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,6,1,4,5,0] [0],.corner [2,34609684600195840,4,0,2,1,4,0,37447909437732096,5,9,6,1,4,5,0] [0]],[0,1,-4,-13598483966856393,2,-5,7534522176590839,3,-1,17685594380071100,4,5,-4,-13598483966856393,5,-5,7534522176590839,3,-1,17685594380071100,-3,3537118876014220,6,-2,364323244229464673]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1216S2O0
namespace FifthStrict.CloudRoute.Crop.P782L1216S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,5195793768613120,6,6,1,11,4,5,9,0,34343137894023424,4,0,2,1,4,0,32518662375291392,5,9,6,1,4,5,0] [0],.corner [1,72057594037927936,6,9,6,1,11,4,5,1,5,0] [6,0,10,5,0,0,0],.corner [1,72057594037927936,5,9,6,1,4,5,0] [0]],[0,1,-3,10611356628042660,2,-2,364323244229464673]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P782L1216S3O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,6,1,4,5,0] [0],.land 782 1246 0 0],[0,1,-7,3738964791692665,0,-5,7378778333989144]⟩
def localLedger : Ledger := fun key => if key = (782,1246,0,0) then some [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,7378778333989144),(-21757574346970227,-16318180760227671),(3738964791692665,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1246S0O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 782 1246 2 0,.corner [1,72057594037927936,5,9,6,1,4,5,0] [0]],[0,1,-5,7614260389577271]⟩
def localLedger : Ledger := fun key => if key = (782,1246,2,0) then some [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,7614260389577271),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1246S2O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 782 1246 3 0,.corner [1,72057594037927936,6,9,6,10,1,4,5,2,1,4,1,1,10,1,0,0] [0]],[0,1,-5,8373615565339942]⟩
def localLedger : Ledger := fun key => if key = (782,1246,3,0) then some [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8373615565339942),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1246S3O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 782 1246 5 0,.corner [1,72057594037927936,6,9,6,10,1,4,5,2,1,4,1,1,10,1,0,0] [0]],[0,1,-5,8064590808700765]⟩
def localLedger : Ledger := fun key => if key = (782,1246,5,0) then some [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-5439393586742557,0),(0,8064590808700765),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1246S5O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 782 1246 6 0,.corner [1,72057594037927936,7,9,6,10,1,4,5,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,-5,8530632665628289]⟩
def localLedger : Ledger := fun key => if key = (782,1246,6,0) then some [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1246S6O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 782 1246 7 0,.corner [1,72057594037927936,5,9,6,1,4,5,0] [0]],[0,1,-5,7560821036686863]⟩
def localLedger : Ledger := fun key => if key = (782,1246,7,0) then some [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,7560821036686863),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1246S7O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 782 1246 8 0,.corner [1,72057594037927936,5,9,6,1,4,12,0] [0]],[0,1,-5,7430714565467921]⟩
def localLedger : Ledger := fun key => if key = (782,1246,8,0) then some [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,7430714565467921),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P782L1246S8O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0782Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P782L1152S0O0.localLedger,P782L1152S0O0.packet,P782L1152S0O0.box),(P782L1152S9O0.localLedger,P782L1152S9O0.packet,P782L1152S9O0.box),(P782L1152S10O0.localLedger,P782L1152S10O0.packet,P782L1152S10O0.box),(P782L1152S11O0.localLedger,P782L1152S11O0.packet,P782L1152S11O0.box),(P782L1152S12O0.localLedger,P782L1152S12O0.packet,P782L1152S12O0.box),(P782L1216S0O0.localLedger,P782L1216S0O0.packet,P782L1216S0O0.box),(P782L1216S1O0.localLedger,P782L1216S1O0.packet,P782L1216S1O0.box),(P782L1216S2O0.localLedger,P782L1216S2O0.packet,P782L1216S2O0.box),(P782L1216S3O0.localLedger,P782L1216S3O0.packet,P782L1216S3O0.box),(P782L1246S0O0.localLedger,P782L1246S0O0.packet,P782L1246S0O0.box),(P782L1246S2O0.localLedger,P782L1246S2O0.packet,P782L1246S2O0.box),(P782L1246S3O0.localLedger,P782L1246S3O0.packet,P782L1246S3O0.box),(P782L1246S5O0.localLedger,P782L1246S5O0.packet,P782L1246S5O0.box),(P782L1246S6O0.localLedger,P782L1246S6O0.packet,P782L1246S6O0.box),(P782L1246S7O0.localLedger,P782L1246S7O0.packet,P782L1246S7O0.box),(P782L1246S8O0.localLedger,P782L1246S8O0.packet,P782L1246S8O0.box)]
private theorem batchOK_Part0782Block0000 : CropRoute.batchPackets batchRows_Part0782Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P782L1152S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1152S0O0
namespace FifthStrict.CloudRoute.Crop.P782L1152S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1152S9O0
namespace FifthStrict.CloudRoute.Crop.P782L1152S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1152S10O0
namespace FifthStrict.CloudRoute.Crop.P782L1152S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1152S11O0
namespace FifthStrict.CloudRoute.Crop.P782L1152S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1152S12O0
namespace FifthStrict.CloudRoute.Crop.P782L1216S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1216S0O0
namespace FifthStrict.CloudRoute.Crop.P782L1216S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1216S1O0
namespace FifthStrict.CloudRoute.Crop.P782L1216S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1216S2O0
namespace FifthStrict.CloudRoute.Crop.P782L1216S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1216S3O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1246S0O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1246S2O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1246S3O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1246S5O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1246S6O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1246S7O0
namespace FifthStrict.CloudRoute.Crop.P782L1246S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0782Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0782Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P782L1246S8O0
