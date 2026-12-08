import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P237L130S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,12,3,1,6,7,10,2,0,4,1,1,2,1,0,0] [0],.land 237 130 0 0],[0,1,-5,1463691496173622]⟩
def localLedger : Ledger := fun key => if key = (237,130,0,0) then some [(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(1463691496173622,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P237L130S0O0
namespace FifthStrict.CloudRoute.Crop.P237L130S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,12,1,6,7,10,1,1,0] [0],.land 237 130 1 0],[0,1,-5,2026078679785498]⟩
def localLedger : Ledger := fun key => if key = (237,130,1,0) then some [(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P237L130S1O0
namespace FifthStrict.CloudRoute.Crop.P237L130S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,48692718300163072,5,0,12,1,6,7,0,23364875737764864,4,0,5,1,7,0] [0],.corner [1,72057594037927936,8,0,11,2,12,3,1,4,10,2,2,6,1,1,12,1,0,0] [0],.corner [1,72057594037927936,9,11,2,12,3,1,6,4,7,10,2,5,8,1,1,4,1,0,2,2,6,1,1,12,1,0,0] [0]],[0,0,1,-9,-4305441243766195,-3,219301370312881648,2,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P237L130S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0237Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P237L130S0O0.localLedger,P237L130S0O0.packet,P237L130S0O0.box),(P237L130S1O0.localLedger,P237L130S1O0.packet,P237L130S1O0.box),(P237L130S2O0.localLedger,P237L130S2O0.packet,P237L130S2O0.box)]
private theorem batchOK_Part0237Block0000 : CropRoute.batchPackets batchRows_Part0237Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P237L130S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0237Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0237Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P237L130S0O0
namespace FifthStrict.CloudRoute.Crop.P237L130S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0237Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0237Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P237L130S1O0
namespace FifthStrict.CloudRoute.Crop.P237L130S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0237Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0237Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P237L130S2O0
