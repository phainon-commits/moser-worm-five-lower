import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P497L435S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,11,2,12,1,0] [0],.land 497 435 12 0],[0,1,-5,-14444833195037143]⟩
def localLedger : Ledger := fun key => if key = (497,435,12,0) then some [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444833195037143,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P497L435S12O0
namespace FifthStrict.CloudRoute.Crop.P497L435S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,11,2,8,3,1,6,2,2,6,1,1,8,1,0,0] [0],.land 497 435 13 0],[0,1,-5,-14770942807222713]⟩
def localLedger : Ledger := fun key => if key = (497,435,13,0) then some [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14770942807222713,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P497L435S13O0
namespace FifthStrict.CloudRoute.Crop.P497L664S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(214879971717863873,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841)]
def packet : CropRoute.Packet := ⟨#[.corner [4,4437490654372096,6,0,2,12,9,1,10,0,8239953615077376,5,0,2,9,3,10,0,33569654137510912,6,0,2,12,9,3,10,0,25810495630967552,6,2,9,3,4,10,0,2,0,3,1,1,9,1,0,0] [0],.corner [2,59760228824793088,5,0,2,9,3,10,0,12297365213134848,5,0,8,9,3,10,0] [0],.corner [3,6367264813414400,6,10,0,7,8,9,3,0,59760228824793088,5,0,2,9,3,10,0,5930100399720448,5,0,8,9,3,10,0] [0]],[0,1,-1,73100456770960552,0,2,-1,73100456770960552,-2,208690013684838987]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P497L664S0O0
namespace FifthStrict.CloudRoute.Crop.P497L664S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(198078657056796327,205152894808824767),(212227132560853208,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [4,4437490654372096,6,0,2,12,9,1,10,0,8239953615077376,5,0,2,9,3,10,0,33569654137510912,6,0,2,12,9,3,10,0,25810495630967552,6,2,9,3,4,10,0,2,0,3,1,1,9,1,0,0] [0],.corner [4,4437490654372096,6,0,2,12,9,1,10,0,8239953615077376,5,0,2,9,3,10,0,33569654137510912,6,0,2,12,9,3,10,0,25810495630967552,6,2,9,3,4,10,0,2,0,3,1,1,9,1,0,0] [12,0,0],.corner [2,12372651050587392,5,0,8,9,3,10,0,59684942987340544,5,0,2,9,3,10,0] [0],.corner [1,72057594037927936,6,0,8,5,3,6,10,2,1,4,1,1,5,1,0,0] [0],.corner [3,8652969617127168,5,0,8,5,3,10,0,19219997263928832,5,0,2,9,3,10,0,44184627156871936,6,0,2,12,9,3,10,0] [10,12,0,6,0,0,0]],[0,1,2,-1,73100456770960552,0,-9,-7534522176590841,-3,213995691998860318,0,3,0,-9,-7534522176590841,-3,213995691998860318,-6,19037877553598947,0,1,2,-1,73100456770960552,0,-9,-7534522176590841,-3,213995691998860318,0,1,4,-1,73100456770960552,0,-9,-7534522176590841,-3,213995691998860318,-6,19037877553598947,-2,201615775932810547]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P497L664S1O0
namespace FifthStrict.CloudRoute.Crop.P497L664S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,9,3,10,0] [0],.land 497 664 2 0],[0,1,-7,-14999792681855589]⟩
def localLedger : Ledger := fun key => if key = (497,664,2,0) then some [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-14999792681855589,-12916323731298583),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P497L664S2O0
namespace FifthStrict.CloudRoute.Crop.P497L664S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [3,37960810110916864,6,0,7,8,9,3,10,0,33930298645019136,6,0,2,12,9,1,10,0,166485281991936,5,0,7,8,3,10,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P497L664S3O0
namespace FifthStrict.CloudRoute.Crop.P497L664S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.land 497 664 4 0,.corner [1,72057594037927936,7,0,2,9,3,5,6,10,2,1,4,1,1,9,1,0,0] [0]],[0,1,-7,-9100260916865035]⟩
def localLedger : Ledger := fun key => if key = (497,664,4,0) then some [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-9100260916865035),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P497L664S4O0
namespace FifthStrict.CloudRoute.Crop.P497L1102S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(223722768907899423,224607048626902978),(13598483966856391,16318180760227669),(-11032693187150874,-10763603109415486),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-4036351166030808)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,8,12,9,1,10,0] [0],.land 497 1102 0 0],[0,1,-7,-14398517455893324]⟩
def localLedger : Ledger := fun key => if key = (497,1102,0,0) then some [(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(223722768907899423,224607048626902978),(13598483966856391,16318180760227669),(-11032693187150874,-10763603109415486),(8159090380113834,10878787173485113),(-14398517455893324,-12916323731298583),(0,2719696793371278),(-4305441243766195,-4036351166030808)] else (none)
end FifthStrict.CloudRoute.Crop.P497L1102S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0497Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P497L435S12O0.localLedger,P497L435S12O0.packet,P497L435S12O0.box),(P497L435S13O0.localLedger,P497L435S13O0.packet,P497L435S13O0.box),(P497L664S0O0.localLedger,P497L664S0O0.packet,P497L664S0O0.box),(P497L664S1O0.localLedger,P497L664S1O0.packet,P497L664S1O0.box),(P497L664S2O0.localLedger,P497L664S2O0.packet,P497L664S2O0.box),(P497L664S3O0.localLedger,P497L664S3O0.packet,P497L664S3O0.box),(P497L664S4O0.localLedger,P497L664S4O0.packet,P497L664S4O0.box),(P497L1102S0O0.localLedger,P497L1102S0O0.packet,P497L1102S0O0.box)]
private theorem batchOK_Part0497Block0002 : CropRoute.batchPackets batchRows_Part0497Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P497L435S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0497Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0497Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P497L435S12O0
namespace FifthStrict.CloudRoute.Crop.P497L435S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0497Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0497Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P497L435S13O0
namespace FifthStrict.CloudRoute.Crop.P497L664S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0497Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0497Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P497L664S0O0
namespace FifthStrict.CloudRoute.Crop.P497L664S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0497Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0497Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P497L664S1O0
namespace FifthStrict.CloudRoute.Crop.P497L664S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0497Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0497Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P497L664S2O0
namespace FifthStrict.CloudRoute.Crop.P497L664S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0497Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0497Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P497L664S3O0
namespace FifthStrict.CloudRoute.Crop.P497L664S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0497Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0497Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P497L664S4O0
namespace FifthStrict.CloudRoute.Crop.P497L1102S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0497Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0497Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P497L1102S0O0
