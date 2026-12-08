import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P4L90S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,2,5,6,10,1,4,8,9,2,4,6,1,1,4,1,0,2,0,3,1,1,9,1,0,0] [0],.land 4 90 1 0],[0,1,-7,93032839086428]⟩
def localLedger : Ledger := fun key => if key = (4,90,1,0) then some [(7074237752028440,9432317002704587),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(93032839086428,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P4L90S1O0
namespace FifthStrict.CloudRoute.Crop.P4L90S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,64303548797150976,5,2,3,1,4,0,0,7754045240776960,4,2,3,1,4,0] [0],.land 4 90 2 0,.corner [1,72057594037927936,7,2,3,10,1,7,8,9,2,1,4,1,1,10,1,0,0] [0]],[0,1,2,-7,8114671557133065,-5,-3275611403598698]⟩
def localLedger : Ledger := fun key => if key = (4,90,2,0) then some [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-3275611403598698,0),(-21757574346970227,-16318180760227671),(4305441243766194,8114671557133065),(-10878787173485114,-5439393586742557),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P4L90S2O0
namespace FifthStrict.CloudRoute.Crop.P4L90S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,64303548797150976,5,2,3,1,4,0,0,7754045240776960,4,2,3,1,4,0] [0],.land 4 90 5 0,.corner [1,72057594037927936,8,2,3,10,1,7,8,12,9,2,1,5,1,1,10,1,0,0] [0]],[0,1,2,-7,7425052279728420,-5,-2519213471495343]⟩
def localLedger : Ledger := fun key => if key = (4,90,5,0) then some [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2519213471495343,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P4L90S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0004Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P4L90S1O0.localLedger,P4L90S1O0.packet,P4L90S1O0.box),(P4L90S2O0.localLedger,P4L90S2O0.packet,P4L90S2O0.box),(P4L90S5O0.localLedger,P4L90S5O0.packet,P4L90S5O0.box)]
private theorem batchOK_Part0004Block0000 : CropRoute.batchPackets batchRows_Part0004Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P4L90S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0004Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0004Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P4L90S1O0
namespace FifthStrict.CloudRoute.Crop.P4L90S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0004Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0004Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P4L90S2O0
namespace FifthStrict.CloudRoute.Crop.P4L90S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0004Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0004Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P4L90S5O0
