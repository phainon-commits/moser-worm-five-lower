import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P783L4807S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(5919981710178516,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,6,1,7,8,4,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.corner [1,72057594037927936,8,9,2,6,1,11,8,4,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,11,7,8,12,0] [0]],[0,1,2,3,-7,10763603109415485,0,-6,-8159090380113836,-3,10611356628042660,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L4807S0O0
namespace FifthStrict.CloudRoute.Crop.P783L4807S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(5381801554707742,5919981710178516),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,8,12,0] [0]],[0,0,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L4807S1O0
namespace FifthStrict.CloudRoute.Crop.P783L4807S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 4807 2 0,.corner [1,72057594037927936,6,9,2,1,7,8,12,0] [0]],[0,1,-7,11219856662768898]⟩
def localLedger : Ledger := fun key => if key = (783,4807,2,0) then some [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,11219856662768898),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4807S2O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,6,1,4,0] [0],.corner [1,72057594037927936,6,9,2,10,1,4,8,2,0,3,1,1,2,1,0,0] [0],.land 783 4815 0 0],[0,1,2,-9,365587085655188,-7,8902361940599270]⟩
def localLedger : Ledger := fun key => if key = (783,4815,0,0) then some [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(8902361940599270,12916323731298582),(-8159090380113836,-5439393586742557),(365587085655188,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4815S0O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,10,1,8,0] [0],.land 783 4815 1 0],[0,1,-9,239029450942614]⟩
def localLedger : Ledger := fun key => if key = (783,4815,1,0) then some [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(239029450942614,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4815S1O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,10,1,8,0] [0],.land 783 4815 2 0],[0,1,-9,112471816230040,0,-7,12591044943172271]⟩
def localLedger : Ledger := fun key => if key = (783,4815,2,0) then some [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12591044943172271),(-8159090380113836,-5439393586742557),(112471816230040,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4815S2O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 4815 3 0,.corner [1,72057594037927936,5,9,2,10,1,8,0] [0]],[0,1,-7,12060466863872498]⟩
def localLedger : Ledger := fun key => if key = (783,4815,3,0) then some [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12060466863872498),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4815S3O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,6,10,1,4,1,5,0] [0],.corner [1,72057594037927936,5,9,2,10,1,8,0] [0],.land 783 4815 4 0],[0,1,2,-9,494745999512532,1,-7,12598648460495153,-7,9136746559030199]⟩
def localLedger : Ledger := fun key => if key = (783,4815,4,0) then some [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(9136746559030199,12598648460495153),(-8159090380113836,-5439393586742557),(494745999512532,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4815S4O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,6,10,1,4,1,5,0] [0],.corner [1,72057594037927936,5,9,2,10,1,8,0] [0],.land 783 4815 5 0],[0,1,2,-9,373597007808444,1,-7,12131960967525049,-7,8754903280160054]⟩
def localLedger : Ledger := fun key => if key = (783,4815,5,0) then some [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8754903280160054,12131960967525049),(-8159090380113836,-5439393586742557),(373597007808444,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4815S5O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,10,1,8,0] [0],.land 783 4815 6 0],[0,1,-9,250644414525588,0,-7,11664298535307612]⟩
def localLedger : Ledger := fun key => if key = (783,4815,6,0) then some [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,11664298535307612),(-8159090380113836,-5439393586742557),(250644414525588,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4815S6O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,10,1,8,4,2,0,3,1,1,2,1,0,0] [0],.land 783 4815 7 0,.corner [1,72057594037927936,5,9,2,10,1,8,0] [0]],[0,1,-9,129496143397441,2,-7,11192456762635976]⟩
def localLedger : Ledger := fun key => if key = (783,4815,7,0) then some [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,11192456762635976),(-8159090380113836,-5439393586742557),(129496143397441,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4815S7O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 4815 9 0,.corner [1,72057594037927936,5,9,2,10,1,8,0] [0]],[0,1,-7,12640926092069086]⟩
def localLedger : Ledger := fun key => if key = (783,4815,9,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12640926092069086),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4815S9O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 4815 10 0,.corner [1,72057594037927936,5,9,2,1,8,4,0] [0]],[0,1,-7,12640920327461563]⟩
def localLedger : Ledger := fun key => if key = (783,4815,10,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12640920327461563),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4815S10O0
namespace FifthStrict.CloudRoute.Crop.P783L4823S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,7,4,0] [0]],[0,0,-2,449214097253805957]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L4823S0O0
namespace FifthStrict.CloudRoute.Crop.P783L4823S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 4823 1 0,.corner [1,72057594037927936,6,9,2,1,7,8,12,1,3,0] [0]],[0,1,-7,12862952112546571]⟩
def localLedger : Ledger := fun key => if key = (783,4823,1,0) then some [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12862952112546571),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4823S1O0
namespace FifthStrict.CloudRoute.Crop.P783L4848S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,6,1,11,4,2,2,5,1,1,1,1,0,0] [0],.land 783 4848 1 0],[0,1,-7,9024773381350902]⟩
def localLedger : Ledger := fun key => if key = (783,4848,1,0) then some [(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9024773381350902,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L4848S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0783Block0038 : List (Ledger × CropRoute.Packet × Box) := [(P783L4807S0O0.localLedger,P783L4807S0O0.packet,P783L4807S0O0.box),(P783L4807S1O0.localLedger,P783L4807S1O0.packet,P783L4807S1O0.box),(P783L4807S2O0.localLedger,P783L4807S2O0.packet,P783L4807S2O0.box),(P783L4815S0O0.localLedger,P783L4815S0O0.packet,P783L4815S0O0.box),(P783L4815S1O0.localLedger,P783L4815S1O0.packet,P783L4815S1O0.box),(P783L4815S2O0.localLedger,P783L4815S2O0.packet,P783L4815S2O0.box),(P783L4815S3O0.localLedger,P783L4815S3O0.packet,P783L4815S3O0.box),(P783L4815S4O0.localLedger,P783L4815S4O0.packet,P783L4815S4O0.box),(P783L4815S5O0.localLedger,P783L4815S5O0.packet,P783L4815S5O0.box),(P783L4815S6O0.localLedger,P783L4815S6O0.packet,P783L4815S6O0.box),(P783L4815S7O0.localLedger,P783L4815S7O0.packet,P783L4815S7O0.box),(P783L4815S9O0.localLedger,P783L4815S9O0.packet,P783L4815S9O0.box),(P783L4815S10O0.localLedger,P783L4815S10O0.packet,P783L4815S10O0.box),(P783L4823S0O0.localLedger,P783L4823S0O0.packet,P783L4823S0O0.box),(P783L4823S1O0.localLedger,P783L4823S1O0.packet,P783L4823S1O0.box),(P783L4848S1O0.localLedger,P783L4848S1O0.packet,P783L4848S1O0.box)]
private theorem batchOK_Part0783Block0038 : CropRoute.batchPackets batchRows_Part0783Block0038 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P783L4807S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4807S0O0
namespace FifthStrict.CloudRoute.Crop.P783L4807S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4807S1O0
namespace FifthStrict.CloudRoute.Crop.P783L4807S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4807S2O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4815S0O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4815S1O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4815S2O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4815S3O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4815S4O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4815S5O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4815S6O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4815S7O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4815S9O0
namespace FifthStrict.CloudRoute.Crop.P783L4815S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4815S10O0
namespace FifthStrict.CloudRoute.Crop.P783L4823S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4823S0O0
namespace FifthStrict.CloudRoute.Crop.P783L4823S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4823S1O0
namespace FifthStrict.CloudRoute.Crop.P783L4848S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0038 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0038 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L4848S1O0
