import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P498L158S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 498 158 0 0,.corner [1,72057594037927936,7,0,2,12,9,6,7,10,1,1,0] [0]],[0,1,-7,-279411967793350]⟩
def localLedger : Ledger := fun key => if key = (498,158,0,0) then some [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,-279411967793350),(0,10878787173485113),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P498L158S0O0
namespace FifthStrict.CloudRoute.Crop.P498L158S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 498 158 1 0,.corner [1,72057594037927936,7,0,2,12,9,6,7,10,1,1,0] [0]],[0,1,-7,-279412688369290]⟩
def localLedger : Ledger := fun key => if key = (498,158,1,0) then some [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,-279412688369290),(0,10878787173485113),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P498L158S1O0
namespace FifthStrict.CloudRoute.Crop.P498L158S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 498 158 2 0,.corner [1,72057594037927936,6,0,2,12,9,6,10,0] [0]],[0,1,-7,-516003710329661]⟩
def localLedger : Ledger := fun key => if key = (498,158,2,0) then some [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,-516003710329661),(0,10878787173485113),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P498L158S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0498Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P498L158S0O0.localLedger,P498L158S0O0.packet,P498L158S0O0.box),(P498L158S1O0.localLedger,P498L158S1O0.packet,P498L158S1O0.box),(P498L158S2O0.localLedger,P498L158S2O0.packet,P498L158S2O0.box)]
private theorem batchOK_Part0498Block0000 : CropRoute.batchPackets batchRows_Part0498Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P498L158S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0498Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0498Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P498L158S0O0
namespace FifthStrict.CloudRoute.Crop.P498L158S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0498Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0498Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P498L158S1O0
namespace FifthStrict.CloudRoute.Crop.P498L158S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0498Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0498Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P498L158S2O0
