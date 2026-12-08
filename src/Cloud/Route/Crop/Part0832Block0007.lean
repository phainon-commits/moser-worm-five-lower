import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P832L4713S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,6,2,7,1,3,4,12,1,6,0] [0],.land 832 4713 2 0],[0,1,-7,-6328238420719206]⟩
def localLedger : Ledger := fun key => if key = (832,4713,2,0) then some [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6328238420719206,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P832L4713S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0832Block0007 : List (Ledger × CropRoute.Packet × Box) := [(P832L4713S2O0.localLedger,P832L4713S2O0.packet,P832L4713S2O0.box)]
private theorem batchOK_Part0832Block0007 : CropRoute.batchPackets batchRows_Part0832Block0007 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P832L4713S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0007 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0007 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L4713S2O0
