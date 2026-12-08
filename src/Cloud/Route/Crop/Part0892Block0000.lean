import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P892L336S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,3,1,8,5,1,4,0] [0],.land 892 336 0 0,.corner [4,49130585360139008,7,1,4,0,9,2,10,3,2,1,4,1,1,0,1,0,0,1605847071532800,5,0,2,3,1,4,0,12991356722306816,6,1,4,0,2,10,3,2,0,3,1,1,4,1,0,0,8329804883949312,5,0,2,3,11,4,0] [0]],[0,1,2,-7,11098225605760696,-5,1317451329649588]⟩
def localLedger : Ledger := fun key => if key = (892,336,0,0) then some [(0,1179039625338073),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(1317451329649588,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,11098225605760696),(0,5439393586742556),(-1614540466412324,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P892L336S0O0
namespace FifthStrict.CloudRoute.Crop.P892L336S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(382008838609535774,389083076361564214),(0,7074237752028440),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,3,7,8,2,1,4,1,1,2,1,0,0] [0],.land 892 336 1 0,.corner [4,49130585360139008,7,1,4,0,9,2,10,3,2,1,4,1,1,0,1,0,0,1605847071532800,5,0,2,3,1,4,0,12991356722306816,6,1,4,0,2,10,3,2,0,3,1,1,4,1,0,0,8329804883949312,5,0,2,3,11,4,0] [4,0,0]],[0,1,2,-7,10561076594460605,-5,1456665880754924]⟩
def localLedger : Ledger := fun key => if key = (892,336,1,0) then some [(0,4716158501352293),(382008838609535774,389083076361564214),(0,7074237752028440),(16318180760227669,21757574346970226),(1456665880754924,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,10561076594460605),(0,5439393586742556),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P892L336S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0892Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P892L336S0O0.localLedger,P892L336S0O0.packet,P892L336S0O0.box),(P892L336S1O0.localLedger,P892L336S1O0.packet,P892L336S1O0.box)]
private theorem batchOK_Part0892Block0000 : CropRoute.batchPackets batchRows_Part0892Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P892L336S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0892Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0892Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P892L336S0O0
namespace FifthStrict.CloudRoute.Crop.P892L336S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0892Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0892Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P892L336S1O0
