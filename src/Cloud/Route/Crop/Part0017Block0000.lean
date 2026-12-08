import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P17L154S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,2,10,1,6,7,4,2,0,4,1,1,8,1,0,0] [0],.land 17 154 0 0,.corner [1,72057594037927936,7,0,2,10,1,6,7,4,1,4,0] [0]],[0,1,-9,-3142554173903902,2,-7,-230548992700290]⟩
def localLedger : Ledger := fun key => if key = (17,154,0,0) then some [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-4305441243766195,-230548992700290),(0,2719696793371278),(-3142554173903902,0)] else (none)
end FifthStrict.CloudRoute.Crop.P17L154S0O0
namespace FifthStrict.CloudRoute.Crop.P17L154S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,2,10,1,6,7,4,2,0,4,1,1,8,1,0,0] [0],.land 17 154 1 0,.corner [1,72057594037927936,7,0,2,10,1,6,7,4,1,4,0] [0]],[0,1,-9,-3236025843738022,2,-7,-748866472374510]⟩
def localLedger : Ledger := fun key => if key = (17,154,1,0) then some [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,-748866472374510),(0,2719696793371278),(-3236025843738022,0)] else (none)
end FifthStrict.CloudRoute.Crop.P17L154S1O0
namespace FifthStrict.CloudRoute.Crop.P17L154S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,2,10,1,6,7,4,2,0,4,1,1,8,1,0,0] [0],.land 17 154 2 0,.corner [1,72057594037927936,7,0,2,10,1,6,7,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,-3329497513572141,2,-7,-1267183231472789]⟩
def localLedger : Ledger := fun key => if key = (17,154,2,0) then some [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-4305441243766195,-1267183231472789),(0,2719696793371278),(-3329497513572141,0)] else (none)
end FifthStrict.CloudRoute.Crop.P17L154S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0017Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P17L154S0O0.localLedger,P17L154S0O0.packet,P17L154S0O0.box),(P17L154S1O0.localLedger,P17L154S1O0.packet,P17L154S1O0.box),(P17L154S2O0.localLedger,P17L154S2O0.packet,P17L154S2O0.box)]
private theorem batchOK_Part0017Block0000 : CropRoute.batchPackets batchRows_Part0017Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P17L154S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0017Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0017Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P17L154S0O0
namespace FifthStrict.CloudRoute.Crop.P17L154S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0017Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0017Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P17L154S1O0
namespace FifthStrict.CloudRoute.Crop.P17L154S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0017Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0017Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P17L154S2O0
