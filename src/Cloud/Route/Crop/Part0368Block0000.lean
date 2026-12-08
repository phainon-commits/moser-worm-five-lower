import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P368L330S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,11,1,0] [0],.corner [1,72057594037927936,9,0,8,2,5,10,11,3,1,4,2,0,4,1,1,8,1,0,2,0,4,1,1,11,1,0,0] [0],.land 368 330 0 0],[0,1,2,-7,-13985403342938539,-5,-12401447722315615]⟩
def localLedger : Ledger := fun key => if key = (368,330,0,0) then some [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(-12401447722315615,-8610882487532389),(5439393586742556,10878787173485113),(-13985403342938539,-8610882487532389),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P368L330S0O0
namespace FifthStrict.CloudRoute.Crop.P368L330S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,10,1,0] [0],.corner [1,72057594037927936,9,0,8,2,5,10,11,3,1,4,2,0,4,1,1,8,1,0,2,0,4,1,1,11,1,0,0] [0],.land 368 330 1 0],[0,1,2,-7,-14522580456700306,-5,-13637367325463169]⟩
def localLedger : Ledger := fun key => if key = (368,330,1,0) then some [(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(-13637367325463169,-8610882487532389),(5439393586742556,10878787173485113),(-14522580456700306,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P368L330S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0368Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P368L330S0O0.localLedger,P368L330S0O0.packet,P368L330S0O0.box),(P368L330S1O0.localLedger,P368L330S1O0.packet,P368L330S1O0.box)]
private theorem batchOK_Part0368Block0000 : CropRoute.batchPackets batchRows_Part0368Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P368L330S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0368Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0368Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P368L330S0O0
namespace FifthStrict.CloudRoute.Crop.P368L330S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0368Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0368Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P368L330S1O0
