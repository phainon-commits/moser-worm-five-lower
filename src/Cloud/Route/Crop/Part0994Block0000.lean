import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P994L70S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(0,10878787173485113),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.land 994 70 0 0,.corner [1,72057594037927936,6,0,2,1,8,5,10,0] [0]],[0,1,-7,-1883155324315029]⟩
def localLedger : Ledger := fun key => if key = (994,70,0,0) then some [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(0,10878787173485113),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1883155324315029),(-5439393586742557,0),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P994L70S0O0
namespace FifthStrict.CloudRoute.Crop.P994L70S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 994 70 1 0,.corner [1,72057594037927936,8,11,0,2,3,1,8,5,10,2,1,5,1,1,2,1,0,0] [0]],[0,1,-7,-1536289522166834]⟩
def localLedger : Ledger := fun key => if key = (994,70,1,0) then some [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-10878787173485114,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P994L70S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0994Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P994L70S0O0.localLedger,P994L70S0O0.packet,P994L70S0O0.box),(P994L70S1O0.localLedger,P994L70S1O0.packet,P994L70S1O0.box)]
private theorem batchOK_Part0994Block0000 : CropRoute.batchPackets batchRows_Part0994Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P994L70S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0994Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0994Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P994L70S0O0
namespace FifthStrict.CloudRoute.Crop.P994L70S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0994Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0994Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P994L70S1O0
