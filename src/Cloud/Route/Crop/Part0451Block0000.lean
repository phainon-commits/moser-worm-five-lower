import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P451L28S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(212227132560853208,226375608064910089),(221069929750888758,222838489188895868),(0,5439393586742556),(-6996342021120067,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,7,2,8,1,5,6,10,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,0,2,1,5,6,10,0] [0],.corner [1,72057594037927936,7,0,2,8,1,5,6,10,0] [6,0,0]],[0,1,-7,-4305441243766195,2,-2,219301370312881648]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P451L28S0O0
namespace FifthStrict.CloudRoute.Crop.P451L103S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(221069929750888758,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 451 103 0 0,.corner [1,72057594037927936,7,0,2,1,5,6,10,11,1,1,0] [0]],[0,1,-7,-2072741736532579]⟩
def localLedger : Ledger := fun key => if key = (451,103,0,0) then some [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(221069929750888758,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-2072741736532579),(-5439393586742557,0),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P451L103S0O0
namespace FifthStrict.CloudRoute.Crop.P451L103S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 451 103 2 0,.corner [1,72057594037927936,7,11,0,2,1,5,6,10,1,3,0] [0]],[0,1,-7,-118892868434759]⟩
def localLedger : Ledger := fun key => if key = (451,103,2,0) then some [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-118892868434759),(-10878787173485114,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P451L103S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0451Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P451L28S0O0.localLedger,P451L28S0O0.packet,P451L28S0O0.box),(P451L103S0O0.localLedger,P451L103S0O0.packet,P451L103S0O0.box),(P451L103S2O0.localLedger,P451L103S2O0.packet,P451L103S2O0.box)]
private theorem batchOK_Part0451Block0000 : CropRoute.batchPackets batchRows_Part0451Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P451L28S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0451Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0451Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P451L28S0O0
namespace FifthStrict.CloudRoute.Crop.P451L103S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0451Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0451Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P451L103S0O0
namespace FifthStrict.CloudRoute.Crop.P451L103S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0451Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0451Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P451L103S2O0
