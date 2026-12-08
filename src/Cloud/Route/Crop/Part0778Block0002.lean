import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P778L485S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,7,1,11,3,4,9,2,1,5,1,1,7,1,0,0] [0],.land 778 485 1 0],[0,1,-7,-7881140821191485]⟩
def localLedger : Ledger := fun key => if key = (778,485,1,0) then some [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-7881140821191485,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P778L485S1O0
namespace FifthStrict.CloudRoute.Crop.P778L485S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,7,1,11,3,4,9,2,1,5,1,1,7,1,0,0] [0],.land 778 485 2 0],[0,1,-7,-7891409028341890]⟩
def localLedger : Ledger := fun key => if key = (778,485,2,0) then some [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-7891409028341890,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P778L485S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0778Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P778L485S1O0.localLedger,P778L485S1O0.packet,P778L485S1O0.box),(P778L485S2O0.localLedger,P778L485S2O0.packet,P778L485S2O0.box)]
private theorem batchOK_Part0778Block0002 : CropRoute.batchPackets batchRows_Part0778Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P778L485S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0778Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0778Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P778L485S1O0
namespace FifthStrict.CloudRoute.Crop.P778L485S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0778Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0778Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P778L485S2O0
