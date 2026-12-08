import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P611L246S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-2690900777353873,-2152720621883098),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 611 246 0 0,.corner [1,72057594037927936,7,0,2,7,1,8,5,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,1,8,5,12,0] [0]],[0,1,-7,-2180423884486918,2,-6,4363026790617545]⟩
def localLedger : Ledger := fun key => if key = (611,246,0,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-2690900777353873,-2152720621883098),(0,4363026790617545),(-4305441243766195,-2180423884486918),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P611L246S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0611Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P611L246S0O0.localLedger,P611L246S0O0.packet,P611L246S0O0.box)]
private theorem batchOK_Part0611Block0000 : CropRoute.batchPackets batchRows_Part0611Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P611L246S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0611Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0611Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P611L246S0O0
