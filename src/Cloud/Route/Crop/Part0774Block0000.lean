import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P774L53S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 774 53 0 0,.corner [1,72057594037927936,7,9,2,7,1,11,4,12,0] [0],.corner [1,72057594037927936,8,9,2,3,1,11,8,5,12,2,1,5,1,1,3,1,0,0] [0]],[0,1,-9,6784874599896959,2,-7,3235005508206445]⟩
def localLedger : Ledger := fun key => if key = (774,53,0,0) then some [(11790396253380733,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(0,3235005508206445),(-10878787173485114,-5439393586742557),(0,6784874599896959)] else (none)
end FifthStrict.CloudRoute.Crop.P774L53S0O0
namespace FifthStrict.CloudRoute.Crop.P774L53S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 774 53 1 0,.corner [1,72057594037927936,8,9,2,3,1,11,4,5,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,2,3,1,11,8,5,1,2,0] [0]],[0,1,-9,6662150429187202,2,-7,4599436227440941]⟩
def localLedger : Ledger := fun key => if key = (774,53,1,0) then some [(11790396253380733,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4599436227440941),(-10878787173485114,-5439393586742557),(0,6662150429187202)] else (none)
end FifthStrict.CloudRoute.Crop.P774L53S1O0
namespace FifthStrict.CloudRoute.Crop.P774L53S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 774 53 2 0,.corner [1,72057594037927936,7,2,3,1,11,4,5,0,2,0,3,1,1,3,1,0,0] [0],.corner [1,72057594037927936,7,2,3,1,11,8,5,0,1,1,0] [0]],[0,1,-9,7641753244006502,2,-7,6016213185864289]⟩
def localLedger : Ledger := fun key => if key = (774,53,2,0) then some [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,6016213185864289),(-5439393586742557,0),(0,7641753244006502)] else (none)
end FifthStrict.CloudRoute.Crop.P774L53S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0774Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P774L53S0O0.localLedger,P774L53S0O0.packet,P774L53S0O0.box),(P774L53S1O0.localLedger,P774L53S1O0.packet,P774L53S1O0.box),(P774L53S2O0.localLedger,P774L53S2O0.packet,P774L53S2O0.box)]
private theorem batchOK_Part0774Block0000 : CropRoute.batchPackets batchRows_Part0774Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P774L53S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0774Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0774Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P774L53S0O0
namespace FifthStrict.CloudRoute.Crop.P774L53S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0774Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0774Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P774L53S1O0
namespace FifthStrict.CloudRoute.Crop.P774L53S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0774Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0774Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P774L53S2O0
