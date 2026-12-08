import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P30L112S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 30 112 2 0,.corner [4,54359669146410240,5,0,5,1,7,8,0,1476812903565056,4,0,2,1,4,0,14276315045788416,5,0,5,6,1,4,0,1944796942164224,5,0,2,1,4,8,0] [0]],[0,1,-5,7434871568067969]⟩
def localLedger : Ledger := fun key => if key = (30,112,2,0) then some [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,7434871568067969),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P30L112S2O0
namespace FifthStrict.CloudRoute.Crop.P30L112S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 30 112 3 0,.corner [4,54359669146410240,5,0,5,1,7,8,0,1476812903565056,4,0,2,1,4,0,14276315045788416,5,0,5,6,1,4,0,1944796942164224,5,0,2,1,4,8,0] [0]],[0,1,-5,7948260308309994]⟩
def localLedger : Ledger := fun key => if key = (30,112,3,0) then some [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,7948260308309994),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P30L112S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0030Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P30L112S2O0.localLedger,P30L112S2O0.packet,P30L112S2O0.box),(P30L112S3O0.localLedger,P30L112S3O0.packet,P30L112S3O0.box)]
private theorem batchOK_Part0030Block0000 : CropRoute.batchPackets batchRows_Part0030Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P30L112S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0030Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0030Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P30L112S2O0
namespace FifthStrict.CloudRoute.Crop.P30L112S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0030Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0030Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P30L112S3O0
