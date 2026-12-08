import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P590L112S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,7,8,1,11,5,4,12,0] [0],.land 590 112 3 0],[0,1,-7,4761502403343524]⟩
def localLedger : Ledger := fun key => if key = (590,112,3,0) then some [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4761502403343524,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L112S3O0
namespace FifthStrict.CloudRoute.Crop.P590L122S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,1,11,5,4,12,2,0,3,1,1,7,1,0,0] [0],.land 590 122 3 0],[0,1,-7,5546483421273903]⟩
def localLedger : Ledger := fun key => if key = (590,122,3,0) then some [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(5546483421273903,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L122S3O0
namespace FifthStrict.CloudRoute.Crop.P590L150S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-679924198342820,0),(6458161865649291,6996342021120065),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,7,1,11,5,4,12,2,2,6,1,1,7,1,0,2,2,5,1,1,0,1,0,0] [0],.land 590 150 0 0,.corner [1,72057594037927936,8,0,9,7,1,11,5,4,12,2,2,6,1,1,1,1,0,0] [0]],[0,1,2,-5,6149764730654185,-4,2471259142663101]⟩
def localLedger : Ledger := fun key => if key = (590,150,0,0) then some [(9432317002704587,18864634005409174),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(2471259142663101,5439393586742556),(4305441243766194,6149764730654185),(-679924198342820,0),(6458161865649291,6996342021120065),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L150S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0590Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P590L112S3O0.localLedger,P590L112S3O0.packet,P590L112S3O0.box),(P590L122S3O0.localLedger,P590L122S3O0.packet,P590L122S3O0.box),(P590L150S0O0.localLedger,P590L150S0O0.packet,P590L150S0O0.box)]
private theorem batchOK_Part0590Block0001 : CropRoute.batchPackets batchRows_Part0590Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P590L112S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L112S3O0
namespace FifthStrict.CloudRoute.Crop.P590L122S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L122S3O0
namespace FifthStrict.CloudRoute.Crop.P590L150S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L150S0O0
