import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P848L4271S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,10,1,3,4,0] [0],.land 848 4271 1 0],[0,1,-7,-8322340101998493]⟩
def localLedger : Ledger := fun key => if key = (848,4271,1,0) then some [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-679924198342820,0),(-8322340101998493,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P848L4271S1O0
namespace FifthStrict.CloudRoute.Crop.P848L4325S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,1,4,0] [0],.land 848 4325 0 0],[0,1,-7,-7956103056845082]⟩
def localLedger : Ledger := fun key => if key = (848,4325,0,0) then some [(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-7956103056845082,0),(0,10878787173485113),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P848L4325S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0848Block0015 : List (Ledger × CropRoute.Packet × Box) := [(P848L4271S1O0.localLedger,P848L4271S1O0.packet,P848L4271S1O0.box),(P848L4325S0O0.localLedger,P848L4325S0O0.packet,P848L4325S0O0.box)]
private theorem batchOK_Part0848Block0015 : CropRoute.batchPackets batchRows_Part0848Block0015 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P848L4271S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0848Block0015 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0848Block0015 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P848L4271S1O0
namespace FifthStrict.CloudRoute.Crop.P848L4325S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0848Block0015 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0848Block0015 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P848L4325S0O0
