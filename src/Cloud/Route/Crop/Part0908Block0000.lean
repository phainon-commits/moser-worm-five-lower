import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P908L40S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-23117422743655867,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,5,11,6,12,9,1,4,2,3,6,1,1,9,1,0,0] [10,0,2,12,0,6,0,1,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P908L40S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0908Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P908L40S0O0.localLedger,P908L40S0O0.packet,P908L40S0O0.box)]
private theorem batchOK_Part0908Block0000 : CropRoute.batchPackets batchRows_Part0908Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P908L40S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0908Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0908Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P908L40S0O0
