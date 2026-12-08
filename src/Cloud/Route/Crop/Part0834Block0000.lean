import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P834L420S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(4421398595017775,5305678314021330),(0,2719696793371278),(-7803612254326228,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-679924198342820,0),(0,269090077735387)]
def packet : CropRoute.Packet := ⟨#[.land 834 420 0 0,.corner [1,72057594037927936,8,0,6,2,1,11,8,5,12,1,3,0] [0]],[0,1,-7,-6476514934850751]⟩
def localLedger : Ledger := fun key => if key = (834,420,0,0) then some [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(4421398595017775,5305678314021330),(0,2719696793371278),(-7803612254326228,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6476514934850751),(-679924198342820,0),(0,269090077735387)] else (none)
end FifthStrict.CloudRoute.Crop.P834L420S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0834Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P834L420S0O0.localLedger,P834L420S0O0.packet,P834L420S0O0.box)]
private theorem batchOK_Part0834Block0000 : CropRoute.batchPackets batchRows_Part0834Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P834L420S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0834Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0834Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P834L420S0O0
