import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P770L123S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,6,7,1,11,4,5,1,1,0] [0],.land 770 123 0 0],[0,1,-7,-5105802234568029]⟩
def localLedger : Ledger := fun key => if key = (770,123,0,0) then some [(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-5105802234568029,0),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P770L123S0O0
namespace FifthStrict.CloudRoute.Crop.P770L123S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(367860363105478894,382008838609535774),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,23012617863012352,5,2,3,1,4,0,0,49044976174915584,6,9,2,10,1,11,4,2,2,4,1,1,1,1,0,0] [0],.corner [2,46031112314132992,5,2,3,1,4,0,0,26026481723794944,5,2,6,1,4,5,0] [0],.corner [1,72057594037927936,7,2,6,7,1,8,4,0,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,6,2,6,1,8,4,0,2,0,3,1,1,6,1,0,0] [0]],[0,0,1,0,-1,14148475504056880,-3,3537118876014220,-5,-4305441243766195,2,-6,-16318180760227671,3,-2,374934600857507334]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P770L123S1O0
namespace FifthStrict.CloudRoute.Crop.P770L381S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,9,6,7,1,11,12,1,3,0] [0],.land 770 381 0 0],[0,1,-7,-12722454215691419]⟩
def localLedger : Ledger := fun key => if key = (770,381,0,0) then some [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-12722454215691419,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P770L381S0O0
namespace FifthStrict.CloudRoute.Crop.P770L381S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,4,9,6,2,7,1,11,12,2,0,4,1,1,9,1,0,0] [0],.land 770 381 1 0],[0,1,-7,-12839964298896591]⟩
def localLedger : Ledger := fun key => if key = (770,381,1,0) then some [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-12839964298896591,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P770L381S1O0
namespace FifthStrict.CloudRoute.Crop.P770L381S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,9,6,2,1,8,12,2,1,4,1,1,6,1,0,0] [0],.land 770 381 4 0],[0,1,0,-7,-5711018290348227,-5,-6200878784984989]⟩
def localLedger : Ledger := fun key => if key = (770,381,4,0) then some [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6200878784984989,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5711018290348227),(-10878787173485114,-8159090380113836),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P770L381S4O0
namespace FifthStrict.CloudRoute.Crop.P770L382S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,6,7,1,11,3,12,4,2,1,5,1,1,7,1,0,0] [0],.land 770 382 1 0],[0,1,-7,-12719764305705983]⟩
def localLedger : Ledger := fun key => if key = (770,382,1,0) then some [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12719764305705983,-8610882487532389),(-10878787173485114,-8159090380113836),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P770L382S1O0
namespace FifthStrict.CloudRoute.Crop.P770L382S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,6,2,1,8,12,4,2,0,3,1,1,6,1,0,0] [0],.land 770 382 5 0],[0,1,0,-7,-5606121888979395,-5,-6308060132660765]⟩
def localLedger : Ledger := fun key => if key = (770,382,5,0) then some [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-6308060132660765,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5606121888979395),(-10878787173485114,-8159090380113836),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P770L382S5O0
namespace FifthStrict.CloudRoute.Crop.P770L458S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,341331971535372243),(0,3537118876014220),(-22437498545313047,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.land 770 458 0 0,.corner [1,72057594037927936,6,4,6,2,1,8,5,1,3,0] [0]],[0,1,-7,-4359420308035946]⟩
def localLedger : Ledger := fun key => if key = (770,458,0,0) then some [(70742377520284405,75458536021636699),(339563412097365133,341331971535372243),(0,3537118876014220),(-22437498545313047,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-6458161865649292,-4359420308035946),(-5439393586742557,-2719696793371279),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P770L458S0O0
namespace FifthStrict.CloudRoute.Crop.P770L629S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 770 629 0 0,.corner [1,72057594037927936,8,9,6,2,7,1,11,12,4,2,0,4,1,1,6,1,0,0] [0]],[0,1,-9,2118035698992941]⟩
def localLedger : Ledger := fun key => if key = (770,629,0,0) then some [(60131020892241743,61310060517579817),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(0,2118035698992941)] else (none)
end FifthStrict.CloudRoute.Crop.P770L629S0O0
namespace FifthStrict.CloudRoute.Crop.P770L629S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,6,2,7,1,11,12,4,2,0,3,1,1,6,1,0,2,0,2,1,1,1,1,0,0] [0],.land 770 629 1 0],[0,1,-7,-12272412026944076]⟩
def localLedger : Ledger := fun key => if key = (770,629,1,0) then some [(56593902016227524,61310060517579817),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12272412026944076,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P770L629S1O0
namespace FifthStrict.CloudRoute.Crop.P770L629S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,7,1,11,12,4,2,1,4,1,1,7,1,0,0] [0],.land 770 629 4 0,.corner [1,72057594037927936,7,9,2,7,1,11,12,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-9,2108725857843241,-7,-11092453071902318]⟩
def localLedger : Ledger := fun key => if key = (770,629,4,0) then some [(56593902016227524,61310060517579817),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-11092453071902318,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2108725857843241)] else (none)
end FifthStrict.CloudRoute.Crop.P770L629S4O0
namespace FifthStrict.CloudRoute.Crop.P770L629S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(360786125353450453,367860363105478894),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,7,1,11,12,4,2,1,4,1,1,7,1,0,0] [0],.land 770 629 5 0],[0,1,-7,-12089890861821945]⟩
def localLedger : Ledger := fun key => if key = (770,629,5,0) then some [(56593902016227524,61310060517579817),(360786125353450453,367860363105478894),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12089890861821945,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P770L629S5O0
namespace FifthStrict.CloudRoute.Crop.P770L629S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 770 629 8 0,.corner [1,72057594037927936,7,9,6,2,1,8,5,4,2,0,3,1,1,6,1,0,0] [0]],[0,1,-7,-5022845208855923]⟩
def localLedger : Ledger := fun key => if key = (770,629,8,0) then some [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-5022845208855923),(-6799241983428197,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P770L629S8O0
namespace FifthStrict.CloudRoute.Crop.P770L629S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 770 629 9 0,.corner [1,72057594037927936,6,9,2,1,8,5,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-4654806723851564]⟩
def localLedger : Ledger := fun key => if key = (770,629,9,0) then some [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-4654806723851564),(-6799241983428197,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P770L629S9O0
namespace FifthStrict.CloudRoute.Crop.P770L629S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [2,61535629494710528,4,9,2,1,4,0,10521964543217408,5,9,2,1,12,4,0] [0],.land 770 629 10 0,.corner [1,72057594037927936,5,9,2,1,8,4,0] [0]],[0,1,2,-7,-6353259699672935,-5,-7734670070366529]⟩
def localLedger : Ledger := fun key => if key = (770,629,10,0) then some [(56593902016227524,61310060517579817),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7734670070366529,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6353259699672935),(-6799241983428197,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P770L629S10O0
namespace FifthStrict.CloudRoute.Crop.P770L633S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [2,61434759875448064,4,9,2,1,4,0,10622834162479872,5,9,2,1,12,4,0] [0],.land 770 633 3 0],[0,1,-5,-7950161908216655]⟩
def localLedger : Ledger := fun key => if key = (770,633,3,0) then some [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-7950161908216655,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P770L633S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0770Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P770L123S0O0.localLedger,P770L123S0O0.packet,P770L123S0O0.box),(P770L123S1O0.localLedger,P770L123S1O0.packet,P770L123S1O0.box),(P770L381S0O0.localLedger,P770L381S0O0.packet,P770L381S0O0.box),(P770L381S1O0.localLedger,P770L381S1O0.packet,P770L381S1O0.box),(P770L381S4O0.localLedger,P770L381S4O0.packet,P770L381S4O0.box),(P770L382S1O0.localLedger,P770L382S1O0.packet,P770L382S1O0.box),(P770L382S5O0.localLedger,P770L382S5O0.packet,P770L382S5O0.box),(P770L458S0O0.localLedger,P770L458S0O0.packet,P770L458S0O0.box),(P770L629S0O0.localLedger,P770L629S0O0.packet,P770L629S0O0.box),(P770L629S1O0.localLedger,P770L629S1O0.packet,P770L629S1O0.box),(P770L629S4O0.localLedger,P770L629S4O0.packet,P770L629S4O0.box),(P770L629S5O0.localLedger,P770L629S5O0.packet,P770L629S5O0.box),(P770L629S8O0.localLedger,P770L629S8O0.packet,P770L629S8O0.box),(P770L629S9O0.localLedger,P770L629S9O0.packet,P770L629S9O0.box),(P770L629S10O0.localLedger,P770L629S10O0.packet,P770L629S10O0.box),(P770L633S3O0.localLedger,P770L633S3O0.packet,P770L633S3O0.box)]
private theorem batchOK_Part0770Block0000 : CropRoute.batchPackets batchRows_Part0770Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P770L123S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L123S0O0
namespace FifthStrict.CloudRoute.Crop.P770L123S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L123S1O0
namespace FifthStrict.CloudRoute.Crop.P770L381S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L381S0O0
namespace FifthStrict.CloudRoute.Crop.P770L381S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L381S1O0
namespace FifthStrict.CloudRoute.Crop.P770L381S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L381S4O0
namespace FifthStrict.CloudRoute.Crop.P770L382S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L382S1O0
namespace FifthStrict.CloudRoute.Crop.P770L382S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L382S5O0
namespace FifthStrict.CloudRoute.Crop.P770L458S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L458S0O0
namespace FifthStrict.CloudRoute.Crop.P770L629S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L629S0O0
namespace FifthStrict.CloudRoute.Crop.P770L629S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L629S1O0
namespace FifthStrict.CloudRoute.Crop.P770L629S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L629S4O0
namespace FifthStrict.CloudRoute.Crop.P770L629S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L629S5O0
namespace FifthStrict.CloudRoute.Crop.P770L629S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L629S8O0
namespace FifthStrict.CloudRoute.Crop.P770L629S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L629S9O0
namespace FifthStrict.CloudRoute.Crop.P770L629S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L629S10O0
namespace FifthStrict.CloudRoute.Crop.P770L633S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0770Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0770Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P770L633S3O0
