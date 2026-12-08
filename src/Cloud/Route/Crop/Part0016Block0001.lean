import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P16L1113S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,5,6,1,11,2,1,4,1,1,5,1,0,0] [0],.land 16 1113 4 0,.corner [2,10196860503149824,5,4,2,10,1,11,0,61860733534778112,6,11,4,0,2,10,1,2,0,3,1,1,4,1,0,0] [0],.corner [1,72057594037927936,6,4,0,5,6,1,11,2,0,3,1,1,0,1,0,0] [0]],[0,1,2,-9,-841645668729925,-7,-13755291019258118,3,-5,-4939756317746729]⟩
def localLedger : Ledger := fun key => if key = (16,1113,4,0) then some [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4939756317746729),(-16318180760227671,-10878787173485114),(-13755291019258118,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-841645668729925)] else (none)
end FifthStrict.CloudRoute.Crop.P16L1113S4O0
namespace FifthStrict.CloudRoute.Crop.P16L1113S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,2,1,11,7,0] [0],.land 16 1113 6 0,.corner [1,72057594037927936,6,4,0,2,1,11,7,1,3,0] [0]],[0,1,2,-7,-5971882633436215,-5,-6529709291921431]⟩
def localLedger : Ledger := fun key => if key = (16,1113,6,0) then some [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-6529709291921431,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5971882633436215),(1359848396685639,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P16L1113S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0016Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P16L1113S4O0.localLedger,P16L1113S4O0.packet,P16L1113S4O0.box),(P16L1113S6O0.localLedger,P16L1113S6O0.packet,P16L1113S6O0.box)]
private theorem batchOK_Part0016Block0001 : CropRoute.batchPackets batchRows_Part0016Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P16L1113S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0016Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0016Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P16L1113S4O0
namespace FifthStrict.CloudRoute.Crop.P16L1113S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0016Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0016Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P16L1113S6O0
