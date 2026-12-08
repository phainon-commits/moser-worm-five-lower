import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P83L125S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,11,7,0] [0],.land 83 125 11 0],[0,1,-5,-3197232917411763]⟩
def localLedger : Ledger := fun key => if key = (83,125,11,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-3197232917411763,0),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P83L125S11O0
namespace FifthStrict.CloudRoute.Crop.P83L194S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 83 194 0 0,.corner [1,72057594037927936,8,0,2,5,1,11,7,4,12,2,0,4,1,1,2,1,0,0] [0]],[0,1,-9,3693337202571910]⟩
def localLedger : Ledger := fun key => if key = (83,194,0,0) then some [(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,3693337202571910)] else (none)
end FifthStrict.CloudRoute.Crop.P83L194S0O0
namespace FifthStrict.CloudRoute.Crop.P83L194S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 83 194 1 0,.corner [1,72057594037927936,7,0,2,5,1,11,4,12,1,5,0] [0],.corner [1,72057594037927936,7,0,2,5,1,11,7,12,2,1,5,1,1,5,1,0,0] [0]],[0,1,-9,4051655838716493,2,-7,-4485954163742488]⟩
def localLedger : Ledger := fun key => if key = (83,194,1,0) then some [(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4485954163742488),(0,2719696793371278),(0,4051655838716493)] else (none)
end FifthStrict.CloudRoute.Crop.P83L194S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0083Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P83L125S11O0.localLedger,P83L125S11O0.packet,P83L125S11O0.box),(P83L194S0O0.localLedger,P83L194S0O0.packet,P83L194S0O0.box),(P83L194S1O0.localLedger,P83L194S1O0.packet,P83L194S1O0.box)]
private theorem batchOK_Part0083Block0000 : CropRoute.batchPackets batchRows_Part0083Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P83L125S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0083Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0083Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P83L125S11O0
namespace FifthStrict.CloudRoute.Crop.P83L194S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0083Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0083Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P83L194S0O0
namespace FifthStrict.CloudRoute.Crop.P83L194S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0083Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0083Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P83L194S1O0
