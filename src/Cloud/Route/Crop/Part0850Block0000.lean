import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P850L176S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.land 850 176 1 0,.corner [1,72057594037927936,7,0,2,1,11,8,5,12,1,1,0] [0]],[0,1,-7,-5809109572536118]⟩
def localLedger : Ledger := fun key => if key = (850,176,1,0) then some [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-5809109572536118),(0,1359848396685639),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P850L176S1O0
namespace FifthStrict.CloudRoute.Crop.P850L182S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,2719696793371278),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,538180155470774)]
def packet : CropRoute.Packet := ⟨#[.land 850 182 0 0,.corner [1,72057594037927936,7,0,2,1,11,8,5,12,1,1,0] [0]],[0,1,-7,-5582793963485556]⟩
def localLedger : Ledger := fun key => if key = (850,182,0,0) then some [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,2719696793371278),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-5582793963485556),(1359848396685639,2719696793371278),(0,538180155470774)] else (none)
end FifthStrict.CloudRoute.Crop.P850L182S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0850Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P850L176S1O0.localLedger,P850L176S1O0.packet,P850L176S1O0.box),(P850L182S0O0.localLedger,P850L182S0O0.packet,P850L182S0O0.box)]
private theorem batchOK_Part0850Block0000 : CropRoute.batchPackets batchRows_Part0850Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P850L176S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0850Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0850Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P850L176S1O0
namespace FifthStrict.CloudRoute.Crop.P850L182S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0850Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0850Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P850L182S0O0
