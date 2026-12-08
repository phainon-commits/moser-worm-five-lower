import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P667L288S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(316572139403272702,318340698841279812),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-17678029156913310,-16318180760227671),(-1614540466412324,-1076360310941549),(0,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,12,1,10,4,2,0,3,1,1,6,1,0,0] [12,0,9,1,0,4,0,0,0],.land 667 288 0 0,.corner [1,72057594037927936,8,0,6,2,7,1,9,10,4,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,10,0,6,2,7,12,1,9,3,10,4,2,2,7,1,1,7,1,2,2,5,1,1,1,1,0,0,2,0,3,1,1,10,1,0,0] [0]],[0,1,2,-9,7768894545230784,3,-5,3995113685826812,-5,1198769589965359]⟩
def localLedger : Ledger := fun key => if key = (667,288,0,0) then some [(56593902016227524,66026219018932111),(316572139403272702,318340698841279812),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(1198769589965359,3995113685826812),(-17678029156913310,-16318180760227671),(-1614540466412324,-1076360310941549),(0,5439393586742556),(4305441243766194,7768894545230784)] else (none)
end FifthStrict.CloudRoute.Crop.P667L288S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0667Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P667L288S0O0.localLedger,P667L288S0O0.packet,P667L288S0O0.box)]
private theorem batchOK_Part0667Block0000 : CropRoute.batchPackets batchRows_Part0667Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P667L288S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0667Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0667Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P667L288S0O0
