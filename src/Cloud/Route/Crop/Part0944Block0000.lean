import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P944L126S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4843621399236970,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [4,37923959007765760,7,12,1,3,10,0,11,2,0,1411695857816064,6,2,12,1,4,10,0,0,28432335428156416,7,12,1,4,10,0,11,2,2,0,4,1,1,1,1,0,0,4289603744189696,6,12,1,10,0,11,2,0] [12,0,10,0,1,0,9,0,0],.land 944 126 0 0,.corner [1,72057594037927936,8,0,2,7,12,1,8,5,10,2,0,4,1,1,2,1,0,0] [0]],[0,1,2,-7,-8715288897261763,-5,-10124259856522984]⟩
def localLedger : Ledger := fun key => if key = (944,126,0,0) then some [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-2719696793371279,-1359848396685640),(-10124259856522984,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8715288897261763),(0,2719696793371278),(-4843621399236970,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P944L126S0O0
namespace FifthStrict.CloudRoute.Crop.P944L126S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [3,35287325634101760,7,12,1,3,10,0,11,2,0,20676014205141248,6,2,12,1,4,10,0,0,16094254198684928,5,0,2,7,1,10,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P944L126S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0944Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P944L126S0O0.localLedger,P944L126S0O0.packet,P944L126S0O0.box),(P944L126S3O0.localLedger,P944L126S3O0.packet,P944L126S3O0.box)]
private theorem batchOK_Part0944Block0000 : CropRoute.batchPackets batchRows_Part0944Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P944L126S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0944Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0944Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P944L126S0O0
namespace FifthStrict.CloudRoute.Crop.P944L126S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0944Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0944Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P944L126S3O0
