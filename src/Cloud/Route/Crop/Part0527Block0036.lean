import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L2635S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.land 527 2635 3 0],[0,0,1,-9,671252517260317,0,-7,14143156151262013,-5,8957148049922247]⟩
def localLedger : Ledger := fun key => if key = (527,2635,3,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8957148049922247,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14143156151262013),(-2719696793371279,0),(671252517260317,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2635S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,10,1,4,5,2,0,5,1,1,9,1,2,3,5,1,1,1,1,0,0,0] [0]],[0,1,-1,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2648S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,2,10,1,4,5,0,0] [0]],[0,1,-1,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2648S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,10,1,4,5,9,2,2,6,1,1,10,1,0,0] [0],.land 527 2648 2 0,.corner [1,72057594037927936,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0]],[0,1,-7,13172261496682196,2,-5,12656917833913923]⟩
def localLedger : Ledger := fun key => if key = (527,2648,2,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10763603109415485,12656917833913923),(-14958332363542032,-13598483966856393),(13172261496682196,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2648S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,10,1,8,4,5,9,2,3,7,1,1,8,1,0,0] [0],.land 527 2648 4 0,.corner [1,72057594037927936,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0]],[0,1,-9,3269888589480204,0,-7,16148079442013917,2,-5,11877449221927445]⟩
def localLedger : Ledger := fun key => if key = (527,2648,4,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10763603109415485,11877449221927445),(-16318180760227671,-14958332363542032),(15069044353181679,16148079442013917),(-5439393586742557,-2719696793371279),(3269888589480204,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2648S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,10,1,8,5,0] [0],.land 527 2648 5 0,.corner [1,72057594037927936,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0]],[0,1,-9,3274180339781103,0,-7,15912898587168868,2,-5,12633733303032220]⟩
def localLedger : Ledger := fun key => if key = (527,2648,5,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10763603109415485,12633733303032220),(-14958332363542032,-13598483966856393),(15069044353181679,15912898587168868),(-5439393586742557,-2719696793371279),(3274180339781103,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2648S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,10,1,4,5,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,10,1,4,5,0] [0],.land 527 2648 7 0,.corner [1,72057594037927936,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0]],[0,1,2,-9,439979345739945,-7,13493406340638553,3,-5,12619688557378287]⟩
def localLedger : Ledger := fun key => if key = (527,2648,7,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12619688557378287),(-14958332363542032,-13598483966856393),(13493406340638553,15069044353181679),(-5439393586742557,-2719696793371279),(439979345739945,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2648S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2648 8 0,.corner [1,72057594037927936,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0]],[0,1,-5,12457956728712039]⟩
def localLedger : Ledger := fun key => if key = (527,2648,8,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12457956728712039),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2648S8O0
namespace FifthStrict.CloudRoute.Crop.P527L2653S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(314803579965265592,315687859684269147),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [3,47380777650572544,6,5,0,2,7,1,8,2,0,3,1,1,0,1,0,0,704707390596352,5,0,2,7,1,4,0,23972108996759040,5,0,7,1,4,5,0] [0],.land 527 2653 0 0],[0,1,-7,10828081685712504]⟩
def localLedger : Ledger := fun key => if key = (527,2653,0,0) then some [(0,2358079250676146),(314803579965265592,315687859684269147),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10828081685712504,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2653S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2653S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,4,5,2,2,5,1,1,10,1,0,0] [0],.corner [3,47380777650572544,6,5,0,2,7,1,8,2,0,3,1,1,0,1,0,0,704707390596352,5,0,2,7,1,4,0,23972108996759040,5,0,7,1,4,5,0] [0]],[0,1,-1,2358079250676146]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2653S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2653S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [3,47380777650572544,6,5,0,2,7,1,8,2,0,3,1,1,0,1,0,0,704707390596352,5,0,2,7,1,4,0,23972108996759040,5,0,7,1,4,5,0] [8,0,0],.land 527 2653 8 0,.corner [1,72057594037927936,7,0,9,7,1,11,4,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,11384387928963519,2,-5,10572822702864728]⟩
def localLedger : Ledger := fun key => if key = (527,2653,8,0) then some [(0,4716158501352293),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10572822702864728),(-13598483966856393,-10878787173485114),(11384387928963519,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2653S8O0
namespace FifthStrict.CloudRoute.Crop.P527L2653S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2653 10 0,.corner [1,72057594037927936,7,0,2,7,1,11,4,5,2,2,5,1,1,1,1,0,0] [0]],[0,1,-5,10299873580680639]⟩
def localLedger : Ledger := fun key => if key = (527,2653,10,0) then some [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10299873580680639),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2653S10O0
namespace FifthStrict.CloudRoute.Crop.P527L2656S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(314803579965265592,315687859684269147),(0,3537118876014220),(-17678029156913310,-16998104958570491),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,4,0] [0],.corner [1,72057594037927936,7,0,2,10,1,8,4,5,2,1,5,1,1,10,1,0,0] [0],.corner [2,47493248214606848,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,24564345823321088,5,0,7,1,4,5,0] [0]],[0,1,2,-1,1179039625338073,-3,1768559438007110]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2656S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2656S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(314803579965265592,315687859684269147),(0,3537118876014220),(-17678029156913310,-16998104958570491),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,10,1,4,0] [0],.corner [3,24433306241629440,6,5,0,2,7,1,8,0,20672558462878208,5,0,7,1,4,5,0,26951729333420288,6,2,10,1,8,4,5,0] [0],.corner [2,47493248214606848,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,24564345823321088,5,0,7,1,4,5,0] [0]],[0,1,2,-1,1179039625338073,-3,1768559438007110]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2656S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2656S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [2,38030764954861824,5,0,7,1,4,5,0,34026829083066112,6,5,0,2,10,1,8,0] [10,0,12,0,6,1,5,0,8,4,2,0,0,0,0,0,0],.corner [2,47493248214606848,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,24564345823321088,5,0,7,1,4,5,0] [0]],[0,1,-1,2358079250676146]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2656S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2656S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,8,4,5,2,0,3,1,1,9,1,0,0] [0],.land 527 2656 7 0],[0,1,-9,153554012318884]⟩
def localLedger : Ledger := fun key => if key = (527,2656,7,0) then some [(0,4716158501352293),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(153554012318884,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2656S7O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0036 : List (Ledger × CropRoute.Packet × Box) := [(P527L2635S3O0.localLedger,P527L2635S3O0.packet,P527L2635S3O0.box),(P527L2648S0O0.localLedger,P527L2648S0O0.packet,P527L2648S0O0.box),(P527L2648S1O0.localLedger,P527L2648S1O0.packet,P527L2648S1O0.box),(P527L2648S2O0.localLedger,P527L2648S2O0.packet,P527L2648S2O0.box),(P527L2648S4O0.localLedger,P527L2648S4O0.packet,P527L2648S4O0.box),(P527L2648S5O0.localLedger,P527L2648S5O0.packet,P527L2648S5O0.box),(P527L2648S7O0.localLedger,P527L2648S7O0.packet,P527L2648S7O0.box),(P527L2648S8O0.localLedger,P527L2648S8O0.packet,P527L2648S8O0.box),(P527L2653S0O0.localLedger,P527L2653S0O0.packet,P527L2653S0O0.box),(P527L2653S3O0.localLedger,P527L2653S3O0.packet,P527L2653S3O0.box),(P527L2653S8O0.localLedger,P527L2653S8O0.packet,P527L2653S8O0.box),(P527L2653S10O0.localLedger,P527L2653S10O0.packet,P527L2653S10O0.box),(P527L2656S0O0.localLedger,P527L2656S0O0.packet,P527L2656S0O0.box),(P527L2656S1O0.localLedger,P527L2656S1O0.packet,P527L2656S1O0.box),(P527L2656S3O0.localLedger,P527L2656S3O0.packet,P527L2656S3O0.box),(P527L2656S7O0.localLedger,P527L2656S7O0.packet,P527L2656S7O0.box)]
private theorem batchOK_Part0527Block0036 : CropRoute.batchPackets batchRows_Part0527Block0036 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L2635S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2635S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2648S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2648S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2648S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2648S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2648S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2648S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2648S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2648S8O0
namespace FifthStrict.CloudRoute.Crop.P527L2653S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2653S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2653S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2653S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2653S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2653S8O0
namespace FifthStrict.CloudRoute.Crop.P527L2653S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2653S10O0
namespace FifthStrict.CloudRoute.Crop.P527L2656S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2656S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2656S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2656S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2656S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2656S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2656S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0036 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0036 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2656S7O0
