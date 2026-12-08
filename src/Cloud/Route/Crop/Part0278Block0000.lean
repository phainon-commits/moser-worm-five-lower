import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P278L104S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(-13598483966856393,-12918559768513574),(-538180155470775,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,8,1,4,0] [0],.land 278 104 0 0,.corner [1,72057594037927936,8,0,2,8,3,1,11,4,7,2,0,4,1,1,2,1,0,0] [0]],[0,1,2,-9,3861523950512076,-7,334056844232012]⟩
def localLedger : Ledger := fun key => if key = (278,104,0,0) then some [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(-13598483966856393,-12918559768513574),(-538180155470775,0),(-16318180760227671,-10878787173485114),(334056844232012,4305441243766194),(0,5439393586742556),(0,3861523950512076)] else (none)
end FifthStrict.CloudRoute.Crop.P278L104S0O0
namespace FifthStrict.CloudRoute.Crop.P278L104S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 278 104 1 0,.corner [1,72057594037927936,8,0,8,2,3,1,11,4,7,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,2,3,1,11,6,7,2,1,5,1,1,3,1,0,0] [0]],[0,1,-9,4729256630011552,2,-7,5820808843504117]⟩
def localLedger : Ledger := fun key => if key = (278,104,1,0) then some [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,5820808843504117),(0,10878787173485113),(0,4729256630011552)] else (none)
end FifthStrict.CloudRoute.Crop.P278L104S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0278Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P278L104S0O0.localLedger,P278L104S0O0.packet,P278L104S0O0.box),(P278L104S1O0.localLedger,P278L104S1O0.packet,P278L104S1O0.box)]
private theorem batchOK_Part0278Block0000 : CropRoute.batchPackets batchRows_Part0278Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P278L104S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0278Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0278Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P278L104S0O0
namespace FifthStrict.CloudRoute.Crop.P278L104S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0278Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0278Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P278L104S1O0
