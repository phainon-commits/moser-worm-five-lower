import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P606L123S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 606 123 3 0,.corner [1,72057594037927936,7,0,2,10,1,11,5,6,2,1,5,1,1,10,1,0,0] [0]],[0,1,-7,8592068249729086]⟩
def localLedger : Ledger := fun key => if key = (606,123,3,0) then some [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8592068249729086),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P606L123S3O0
namespace FifthStrict.CloudRoute.Crop.P606L123S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 606 123 4 0,.corner [1,72057594037927936,7,0,2,3,1,11,5,6,0] [0]],[0,1,-7,7910649126525957]⟩
def localLedger : Ledger := fun key => if key = (606,123,4,0) then some [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,7910649126525957),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P606L123S4O0
namespace FifthStrict.CloudRoute.Crop.P606L123S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 606 123 6 0,.corner [1,72057594037927936,7,0,2,3,1,11,5,6,0] [0]],[0,1,-7,7266580336616448]⟩
def localLedger : Ledger := fun key => if key = (606,123,6,0) then some [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,7266580336616448),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P606L123S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0606Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P606L123S3O0.localLedger,P606L123S3O0.packet,P606L123S3O0.box),(P606L123S4O0.localLedger,P606L123S4O0.packet,P606L123S4O0.box),(P606L123S6O0.localLedger,P606L123S6O0.packet,P606L123S6O0.box)]
private theorem batchOK_Part0606Block0000 : CropRoute.batchPackets batchRows_Part0606Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P606L123S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0606Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0606Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P606L123S3O0
namespace FifthStrict.CloudRoute.Crop.P606L123S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0606Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0606Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P606L123S4O0
namespace FifthStrict.CloudRoute.Crop.P606L123S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0606Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0606Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P606L123S6O0
