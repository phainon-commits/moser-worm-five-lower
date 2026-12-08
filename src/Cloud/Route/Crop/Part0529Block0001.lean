import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P529L1271S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 529 1271 11 0,.corner [1,72057594037927936,7,0,2,10,1,11,8,5,2,1,4,1,1,10,1,0,0] [0]],[0,1,-7,-4322111768146868]⟩
def localLedger : Ledger := fun key => if key = (529,1271,11,0) then some [(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6458161865649292,-4322111768146868),(1359848396685639,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L1271S11O0
namespace FifthStrict.CloudRoute.Crop.P529L1271S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 529 1271 12 0,.corner [1,72057594037927936,7,0,2,10,1,11,8,5,2,1,4,1,1,10,1,0,0] [0]],[0,1,-7,-4455181247632650]⟩
def localLedger : Ledger := fun key => if key = (529,1271,12,0) then some [(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6458161865649292,-4455181247632650),(0,1359848396685639),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L1271S12O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0529Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P529L1271S11O0.localLedger,P529L1271S11O0.packet,P529L1271S11O0.box),(P529L1271S12O0.localLedger,P529L1271S12O0.packet,P529L1271S12O0.box)]
private theorem batchOK_Part0529Block0001 : CropRoute.batchPackets batchRows_Part0529Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P529L1271S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L1271S11O0
namespace FifthStrict.CloudRoute.Crop.P529L1271S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L1271S12O0
