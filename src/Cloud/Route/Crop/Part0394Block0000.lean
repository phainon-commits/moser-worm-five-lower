import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P394L564S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,538180155470774),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 394 564 0 0,.corner [1,72057594037927936,7,0,8,5,1,10,4,11,2,0,3,1,1,8,1,0,0] [0]],[0,1,-9,5924167535816181]⟩
def localLedger : Ledger := fun key => if key = (394,564,0,0) then some [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,538180155470774),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,5924167535816181)] else (none)
end FifthStrict.CloudRoute.Crop.P394L564S0O0
namespace FifthStrict.CloudRoute.Crop.P394L564S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [2,22297316517246976,4,0,2,1,4,0,49760277520680960,7,0,8,2,5,1,10,11,0] [0],.corner [1,72057594037927936,7,0,8,5,12,1,10,11,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,10,0,8,2,5,12,1,9,6,10,11,2,2,7,1,1,5,1,2,2,5,1,1,1,1,0,0,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,8,0,8,2,5,1,9,10,11,0] [0],.corner [1,72057594037927936,10,0,8,5,12,1,9,6,4,10,11,2,1,6,1,1,5,1,2,2,5,1,1,1,1,0,0,2,0,3,1,1,4,1,0,0] [0],.corner [1,72057594037927936,7,0,8,5,1,9,10,11,0] [0]],[0,1,2,3,4,-9,6458161865649291,5,6,-9,6458161865649291,-5,538180155470774,-1,57772941641565597,-3,215764251436867428,-2,145021873916583025]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P394L564S1O0
namespace FifthStrict.CloudRoute.Crop.P394L564S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 394 564 2 0,.corner [1,72057594037927936,8,0,8,5,1,9,10,4,11,2,0,4,1,1,8,1,0,0] [0]],[0,1,-9,6823347590505689]⟩
def localLedger : Ledger := fun key => if key = (394,564,2,0) then some [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,6823347590505689)] else (none)
end FifthStrict.CloudRoute.Crop.P394L564S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0394Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P394L564S0O0.localLedger,P394L564S0O0.packet,P394L564S0O0.box),(P394L564S1O0.localLedger,P394L564S1O0.packet,P394L564S1O0.box),(P394L564S2O0.localLedger,P394L564S2O0.packet,P394L564S2O0.box)]
private theorem batchOK_Part0394Block0000 : CropRoute.batchPackets batchRows_Part0394Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P394L564S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0394Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0394Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P394L564S0O0
namespace FifthStrict.CloudRoute.Crop.P394L564S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0394Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0394Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P394L564S1O0
namespace FifthStrict.CloudRoute.Crop.P394L564S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0394Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0394Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P394L564S2O0
