import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P510L59S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(225491328345906533,226375608064910089),(10878787173485113,13598483966856391),(2152720621883097,4305441243766194),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 510 59 0 0,.corner [1,72057594037927936,8,0,8,5,3,1,9,4,10,1,5,0] [0]],[0,1,-9,3932745676459164]⟩
def localLedger : Ledger := fun key => if key = (510,59,0,0) then some [(0,2358079250676146),(120262041784483484,127336279536511924),(225491328345906533,226375608064910089),(10878787173485113,13598483966856391),(2152720621883097,4305441243766194),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(0,3932745676459164)] else (none)
end FifthStrict.CloudRoute.Crop.P510L59S0O0
namespace FifthStrict.CloudRoute.Crop.P510L59S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(10878787173485113,13598483966856391),(2152720621883097,4305441243766194),(8159090380113834,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,5,3,1,9,4,10,2,2,6,1,1,3,1,0,0] [0],.land 510 59 1 0],[0,1,-7,432494723447226]⟩
def localLedger : Ledger := fun key => if key = (510,59,1,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(10878787173485113,13598483966856391),(2152720621883097,4305441243766194),(8159090380113834,10878787173485113),(432494723447226,4305441243766194),(2719696793371278,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P510L59S1O0
namespace FifthStrict.CloudRoute.Crop.P510L131S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,5,12,3,9,4,10,2,0,4,1,1,8,1,0,0] [0],.land 510 131 1 0],[0,1,-7,4313628427600783]⟩
def localLedger : Ledger := fun key => if key = (510,131,1,0) then some [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(4313628427600783,8610882487532388),(5439393586742556,6799241983428195),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P510L131S1O0
namespace FifthStrict.CloudRoute.Crop.P510L131S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,5,3,4,0] [0],.land 510 131 2 0],[0,1,-7,4447222486371161]⟩
def localLedger : Ledger := fun key => if key = (510,131,2,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(4447222486371161,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P510L131S2O0
namespace FifthStrict.CloudRoute.Crop.P510L131S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,5,3,9,6,4,10,2,1,5,1,1,5,1,0,0] [0],.land 510 131 3 0],[0,1,-7,4787840895116268]⟩
def localLedger : Ledger := fun key => if key = (510,131,3,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(4787840895116268,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P510L131S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0510Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P510L59S0O0.localLedger,P510L59S0O0.packet,P510L59S0O0.box),(P510L59S1O0.localLedger,P510L59S1O0.packet,P510L59S1O0.box),(P510L131S1O0.localLedger,P510L131S1O0.packet,P510L131S1O0.box),(P510L131S2O0.localLedger,P510L131S2O0.packet,P510L131S2O0.box),(P510L131S3O0.localLedger,P510L131S3O0.packet,P510L131S3O0.box)]
private theorem batchOK_Part0510Block0000 : CropRoute.batchPackets batchRows_Part0510Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P510L59S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0510Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0510Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P510L59S0O0
namespace FifthStrict.CloudRoute.Crop.P510L59S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0510Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0510Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P510L59S1O0
namespace FifthStrict.CloudRoute.Crop.P510L131S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0510Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0510Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P510L131S1O0
namespace FifthStrict.CloudRoute.Crop.P510L131S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0510Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0510Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P510L131S2O0
namespace FifthStrict.CloudRoute.Crop.P510L131S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0510Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0510Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P510L131S3O0
