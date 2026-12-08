import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P783L6522S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,1,11,8,12,1,2,0] [0],.corner [1,72057594037927936,7,0,2,1,11,8,12,9,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,2,1,11,4,0] [0],.corner [1,72057594037927936,8,0,2,1,11,4,8,12,9,2,2,6,1,1,11,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0]],[0,1,1,2,-5,12378143575827807,3,-4,-13598483966856393,-5,11839963420357033,4,-1,17685594380071100,0,-3,10611356628042660,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L6522S17O0
namespace FifthStrict.CloudRoute.Crop.P783L6522S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6522 21 0,.corner [1,72057594037927936,5,0,9,2,1,8,0] [0]],[0,1,-7,17180820408980546]⟩
def localLedger : Ledger := fun key => if key = (783,6522,21,0) then some [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17180820408980546),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6522S21O0
namespace FifthStrict.CloudRoute.Crop.P783L6522S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6522 24 0,.corner [1,72057594037927936,5,0,9,2,1,8,0] [0]],[0,1,-7,16747028648840637]⟩
def localLedger : Ledger := fun key => if key = (783,6522,24,0) then some [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,16747028648840637),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6522S24O0
namespace FifthStrict.CloudRoute.Crop.P783L6522S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6522 25 0,.corner [1,72057594037927936,5,0,9,1,7,8,0] [0]],[0,1,-7,15873932002040977]⟩
def localLedger : Ledger := fun key => if key = (783,6522,25,0) then some [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15873932002040977),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6522S25O0
namespace FifthStrict.CloudRoute.Crop.P783L6522S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,1,11,4,8,2,2,5,1,1,1,1,0,0] [0],.land 783 6522 26 0],[0,1,-7,10178781514475841]⟩
def localLedger : Ledger := fun key => if key = (783,6522,26,0) then some [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(10178781514475841,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6522S26O0
namespace FifthStrict.CloudRoute.Crop.P783L6522S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,5,6,1,11,4,8,2,3,7,1,1,1,1,0,0] [0],.land 783 6522 27 0],[0,1,-7,9725167430792038]⟩
def localLedger : Ledger := fun key => if key = (783,6522,27,0) then some [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(9725167430792038,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6522S27O0
namespace FifthStrict.CloudRoute.Crop.P783L6522S31O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6522 31 0,.corner [1,72057594037927936,7,0,9,2,1,11,7,8,2,2,6,1,1,1,1,0,0] [0]],[0,1,-7,16426658424020188]⟩
def localLedger : Ledger := fun key => if key = (783,6522,31,0) then some [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,16426658424020188),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6522S31O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,6,1,4,0] [0],.corner [1,72057594037927936,5,0,6,1,7,4,0] [0],.corner [1,72057594037927936,6,0,9,6,1,11,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-3,10611356628042660,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L6532S0O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(11301783264886259,11839963420357033),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,6,1,4,0] [0],.land 783 6532 1 0,.corner [1,72057594037927936,8,0,9,6,1,11,7,8,4,2,2,6,1,1,1,1,0,0] [0]],[0,1,-7,11374097383958962,2,-6,-6462441366159203]⟩
def localLedger : Ledger := fun key => if key = (783,6532,1,0) then some [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(11301783264886259,11839963420357033),(-10878787173485114,-6462441366159203),(11374097383958962,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6532S1O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11301783264886259),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,6,1,4,0] [0],.land 783 6532 2 0,.corner [1,72057594037927936,9,0,9,2,6,1,11,7,8,4,2,2,7,1,1,6,1,2,0,3,1,1,6,1,0,0,0] [0]],[0,1,-7,11026162967691185,2,-6,-5704395476880201]⟩
def localLedger : Ledger := fun key => if key = (783,6532,2,0) then some [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11301783264886259),(-10878787173485114,-5704395476880201),(11026162967691185,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6532S2O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,1,8,4,0] [0],.corner [1,72057594037927936,7,0,9,6,1,11,7,4,2,2,5,1,1,1,1,0,0] [0]],[0,1,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L6532S3O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,8,4,0] [0],.corner [1,72057594037927936,5,0,9,2,1,8,0] [0],.land 783 6532 4 0,.corner [1,72057594037927936,7,0,9,2,1,7,8,4,2,2,5,1,1,1,1,0,0] [0]],[0,1,2,1,-7,15437554094851047,3,-6,-6790097334312827,-5,10813301232023444,-4,-14844902721743242]⟩
def localLedger : Ledger := fun key => if key = (783,6532,4,0) then some [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-14844902721743242,-10878787173485114),(10813301232023444,12916323731298582),(-10878787173485114,-6790097334312827),(12916323731298582,15437554094851047),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6532S4O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6532 5 0,.corner [1,72057594037927936,7,0,9,2,1,7,8,4,2,3,6,1,1,7,1,0,0] [0]],[0,1,-7,16636855469860407]⟩
def localLedger : Ledger := fun key => if key = (783,6532,5,0) then some [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,16636855469860407),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6532S5O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6532 6 0,.corner [1,72057594037927936,5,0,9,1,7,8,0] [0]],[0,1,-7,15876965626749974]⟩
def localLedger : Ledger := fun key => if key = (783,6532,6,0) then some [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15876965626749974),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6532S6O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(1768559438007110,3537118876014220),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,5,6,1,11,4,8,12,1,2,0] [0],.land 783 6706 0 0],[0,1,-7,1442622576252872]⟩
def localLedger : Ledger := fun key => if key = (783,6706,0,0) then some [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(1768559438007110,3537118876014220),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(1442622576252872,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S0O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,5,2,6,3,1,11,4,8,2,0,4,1,1,5,1,0,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,5,6,10,1,4,8,2,0,3,1,1,5,1,0,0] [0],.corner [2,5522755641983488,7,4,8,0,5,6,10,1,0,66534838395944448,7,12,9,2,10,1,11,4,0] [2,0,0]],[0,1,-5,4305441243766194,2,-2,445676978377791737]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L6706S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0783Block0051 : List (Ledger × CropRoute.Packet × Box) := [(P783L6522S17O0.localLedger,P783L6522S17O0.packet,P783L6522S17O0.box),(P783L6522S21O0.localLedger,P783L6522S21O0.packet,P783L6522S21O0.box),(P783L6522S24O0.localLedger,P783L6522S24O0.packet,P783L6522S24O0.box),(P783L6522S25O0.localLedger,P783L6522S25O0.packet,P783L6522S25O0.box),(P783L6522S26O0.localLedger,P783L6522S26O0.packet,P783L6522S26O0.box),(P783L6522S27O0.localLedger,P783L6522S27O0.packet,P783L6522S27O0.box),(P783L6522S31O0.localLedger,P783L6522S31O0.packet,P783L6522S31O0.box),(P783L6532S0O0.localLedger,P783L6532S0O0.packet,P783L6532S0O0.box),(P783L6532S1O0.localLedger,P783L6532S1O0.packet,P783L6532S1O0.box),(P783L6532S2O0.localLedger,P783L6532S2O0.packet,P783L6532S2O0.box),(P783L6532S3O0.localLedger,P783L6532S3O0.packet,P783L6532S3O0.box),(P783L6532S4O0.localLedger,P783L6532S4O0.packet,P783L6532S4O0.box),(P783L6532S5O0.localLedger,P783L6532S5O0.packet,P783L6532S5O0.box),(P783L6532S6O0.localLedger,P783L6532S6O0.packet,P783L6532S6O0.box),(P783L6706S0O0.localLedger,P783L6706S0O0.packet,P783L6706S0O0.box),(P783L6706S1O0.localLedger,P783L6706S1O0.packet,P783L6706S1O0.box)]
private theorem batchOK_Part0783Block0051 : CropRoute.batchPackets batchRows_Part0783Block0051 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P783L6522S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6522S17O0
namespace FifthStrict.CloudRoute.Crop.P783L6522S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6522S21O0
namespace FifthStrict.CloudRoute.Crop.P783L6522S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6522S24O0
namespace FifthStrict.CloudRoute.Crop.P783L6522S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6522S25O0
namespace FifthStrict.CloudRoute.Crop.P783L6522S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6522S26O0
namespace FifthStrict.CloudRoute.Crop.P783L6522S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6522S27O0
namespace FifthStrict.CloudRoute.Crop.P783L6522S31O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6522S31O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6532S0O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6532S1O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6532S2O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6532S3O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6532S4O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6532S5O0
namespace FifthStrict.CloudRoute.Crop.P783L6532S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6532S6O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S0O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0051 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0051 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S1O0
