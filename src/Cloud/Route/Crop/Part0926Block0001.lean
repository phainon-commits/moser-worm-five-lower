import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P926L449S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.land 926 449 1 0,.corner [1,72057594037927936,8,0,6,7,1,9,4,10,11,1,5,0] [0]],[0,1,-9,16122393792043157]⟩
def localLedger : Ledger := fun key => if key = (926,449,1,0) then some [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,16122393792043157)] else (none)
end FifthStrict.CloudRoute.Crop.P926L449S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0926Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P926L449S1O0.localLedger,P926L449S1O0.packet,P926L449S1O0.box)]
private theorem batchOK_Part0926Block0001 : CropRoute.batchPackets batchRows_Part0926Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P926L449S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0926Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0926Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P926L449S1O0
