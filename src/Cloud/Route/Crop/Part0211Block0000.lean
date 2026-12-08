import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P211L180S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,2,1,7,0] [0],.land 211 180 4 0],[0,1,-5,-4265947197049947]⟩
def localLedger : Ledger := fun key => if key = (211,180,4,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4265947197049947,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,5439393586742556),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P211L180S4O0
namespace FifthStrict.CloudRoute.Crop.P211L268S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 211 268 0 0,.corner [1,72057594037927936,6,0,2,12,9,7,10,1,1,0] [0]],[0,1,-7,-1319146124261360]⟩
def localLedger : Ledger := fun key => if key = (211,268,0,0) then some [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-1319146124261360),(0,10878787173485113),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P211L268S0O0
namespace FifthStrict.CloudRoute.Crop.P211L268S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 211 268 1 0,.corner [1,72057594037927936,6,0,2,12,9,7,10,1,1,0] [0]],[0,1,-7,-1319146844837300]⟩
def localLedger : Ledger := fun key => if key = (211,268,1,0) then some [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-1319146844837300),(0,10878787173485113),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P211L268S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0211Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P211L180S4O0.localLedger,P211L180S4O0.packet,P211L180S4O0.box),(P211L268S0O0.localLedger,P211L268S0O0.packet,P211L268S0O0.box),(P211L268S1O0.localLedger,P211L268S1O0.packet,P211L268S1O0.box)]
private theorem batchOK_Part0211Block0000 : CropRoute.batchPackets batchRows_Part0211Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P211L180S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0211Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0211Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P211L180S4O0
namespace FifthStrict.CloudRoute.Crop.P211L268S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0211Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0211Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P211L268S0O0
namespace FifthStrict.CloudRoute.Crop.P211L268S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0211Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0211Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P211L268S1O0
