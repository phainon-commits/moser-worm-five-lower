import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P449L59S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-6996342021120067,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,8,1,6,10,0] [0],.land 449 59 1 0],[0,1,-5,-8596148871279454]⟩
def localLedger : Ledger := fun key => if key = (449,59,1,0) then some [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8596148871279454,-4305441243766195),(-679924198342820,0),(-6996342021120067,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P449L59S1O0
namespace FifthStrict.CloudRoute.Crop.P449L59S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,0,7,8,2,1,6,10,2,2,6,1,1,8,1,0,0] [0],.land 449 59 5 0],[0,1,-5,-8544577971802449]⟩
def localLedger : Ledger := fun key => if key = (449,59,5,0) then some [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8544577971802449,0),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P449L59S5O0
namespace FifthStrict.CloudRoute.Crop.P449L83S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [2,67765438436218880,6,0,7,8,1,5,6,2,0,3,1,1,7,1,0,0,4292155601709056,5,0,7,8,1,6,0] [0],.corner [1,72057594037927936,8,11,2,12,1,5,6,4,10,2,3,7,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,11,2,12,1,4,0] [0],.corner [1,72057594037927936,5,11,2,1,3,4,0] [0],.corner [1,72057594037927936,6,11,2,1,3,6,10,1,1,0] [6,9,0,2,0,1,4,5,0,0,0,0,0],.corner [1,72057594037927936,7,11,2,1,3,6,0,10,2,1,4,1,1,1,1,0,0] [6,2,0,10,0,9,0,1,0,0,0]],[0,1,0,0,2,0,-7,-4305441243766195,-6,-679924198342820,-6,-1359848396685640,-4,5439393586742556,0,-2,213995691998860318,-6,-2719696793371279,0,2,0,0,3,0,-7,-4305441243766195,-6,-679924198342820,-6,-1359848396685640,-4,5439393586742556,0,-2,213995691998860318,-6,-2719696793371279,-3,219301370312881648,4,5,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P449L83S0O0
namespace FifthStrict.CloudRoute.Crop.P449L83S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(198078657056796327,212227132560853208),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [2,67765438436218880,6,0,7,8,1,5,6,2,0,3,1,1,7,1,0,0,4292155601709056,5,0,7,8,1,6,0] [0],.corner [2,12920195952612864,7,11,12,9,1,5,6,10,0,59137398085315072,5,0,7,8,1,6,0] [10,0,9,0,12,0,5,0,0],.corner [1,72057594037927936,6,11,2,12,1,6,10,2,0,3,1,1,2,1,0,0] [6,2,0,10,0,9,0,0,0],.corner [1,72057594037927936,5,11,2,1,4,10,0] [0],.corner [2,59137398085315072,5,0,7,8,1,6,0,12920195952612864,7,11,12,9,1,5,6,10,0] [10,0,9,0,12,0,5,0,0],.corner [1,72057594037927936,7,11,2,1,3,6,4,10,2,1,3,1,1,1,1,0,2,3,5,1,1,11,1,0,0] [0],.corner [1,72057594037927936,5,11,8,12,1,6,0] [0],.corner [1,72057594037927936,5,11,12,1,6,10,0] [0],.corner [1,72057594037927936,7,11,2,12,9,3,6,10,2,0,4,1,1,2,1,0,0] [0]],[0,1,-6,-2719696793371279,0,2,0,0,3,0,-7,-4305441243766195,-6,-679924198342820,-6,-1359848396685640,-4,5439393586742556,0,-2,213995691998860318,-6,-2719696793371279,-3,205152894808824767,0,4,-6,-2719696793371279,0,0,0,5,0,-7,-4305441243766195,-6,-679924198342820,-6,-1359848396685640,0,0,6,7,8,-8,-16318180760227671,0,-7,-5381801554707744,-7,-6458161865649292,0,-7,-4305441243766195,-6,-679924198342820,-6,-1359848396685640,-4,5439393586742556,0,-2,213995691998860318,-6,-2719696793371279,-3,205152894808824767,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P449L83S1O0
namespace FifthStrict.CloudRoute.Crop.P449L83S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,67765438436218880,6,0,7,8,1,5,6,2,0,3,1,1,7,1,0,0,4292155601709056,5,0,7,8,1,6,0] [0],.corner [2,32333342372727808,5,0,7,8,1,6,0,39724251665200128,6,8,1,5,6,10,11,0] [9,0,0],.corner [1,72057594037927936,5,11,8,1,6,10,0] [0],.corner [1,72057594037927936,7,11,7,2,1,3,6,10,2,1,5,1,1,2,1,0,0] [9,0,5,0,1,4,6,10,0,0,0,0,0],.corner [3,16186446375703296,6,2,1,3,6,10,11,0,49538944194811392,5,0,7,8,1,6,0,6332203467413248,5,11,2,1,3,10,0] [9,0,2,0,1,5,0,4,0,0,0],.corner [1,72057594037927936,6,11,2,1,3,6,10,1,1,0] [6,9,0,2,0,10,1,0,0,4,12,0,0,0,0]],[0,0,1,-6,-2719696793371279,0,-2,215764251436867428,0,2,-6,-2719696793371279,0,-2,215764251436867428,-3,205152894808824767,-6,-5439393586742557,0,-2,219301370312881648,3,-1,66026219018932111,0,0,2,-6,-2719696793371279,0,-2,215764251436867428,0,2,-6,-2719696793371279,0,-2,215764251436867428,-3,219301370312881648,-6,-5439393586742557,0,-2,219301370312881648,0,4,0,-2,215764251436867428,5,-3,219301370312881648,-6,-5439393586742557,0,-2,219301370312881648,-1,66026219018932111,-3,212227132560853208]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P449L83S2O0
namespace FifthStrict.CloudRoute.Crop.P449L83S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,7,2,3,1,5,6,10,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,11,2,1,5,6,10,2,1,3,1,1,1,1,0,0] [6,2,0,9,0,0,0]],[0,1,-3,212227132560853208]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P449L83S3O0
namespace FifthStrict.CloudRoute.Crop.P449L83S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,1,4,10,0] [0],.corner [2,67765438436218880,6,0,7,8,1,5,6,2,0,3,1,1,7,1,0,0,4292155601709056,5,0,7,8,1,6,0] [0],.corner [1,72057594037927936,5,0,7,8,1,6,0] [0],.corner [1,72057594037927936,6,11,2,1,3,6,10,2,1,4,1,1,1,1,0,0] [9,0,2,0,10,0,0],.corner [1,72057594037927936,5,11,12,1,6,10,0] [0],.corner [1,72057594037927936,7,11,2,1,3,4,6,10,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,11,2,1,3,6,10,2,1,4,1,1,1,1,0,0] [6,9,0,2,0,10,0,4,12,0,0,0,0],.corner [1,72057594037927936,5,11,2,1,3,4,0] [0],.corner [1,72057594037927936,5,11,8,1,6,10,0] [0]],[0,1,1,1,1,2,3,-7,-7534522176590841,4,-7,-6458161865649292,1,-7,-4305441243766195,5,4,-7,-6458161865649292,1,-7,-4305441243766195,-4,16318180760227669,-6,-679924198342820,-6,-1359848396685640,1,-2,213995691998860318,-6,-2719696793371279,1,-2,215764251436867428,6,1,-2,215764251436867428,-3,205152894808824767,-6,-5439393586742557,1,-2,219301370312881648,-1,66026219018932111,7,8,1,-2,219301370312881648,-1,66026219018932111,-3,212227132560853208]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P449L83S4O0
namespace FifthStrict.CloudRoute.Crop.P449L83S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,226375608064910089),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,67765438436218880,6,0,7,8,1,5,6,2,0,3,1,1,7,1,0,0,4292155601709056,5,0,7,8,1,6,0] [0],.corner [1,72057594037927936,8,0,2,9,1,5,6,10,11,2,2,4,1,1,1,1,0,2,1,5,1,1,10,1,0,0] [6,2,0,12,0,9,0,0,0],.corner [1,72057594037927936,4,0,2,1,6,0] [0],.corner [2,54599579455726336,5,0,7,8,1,6,0,17458014582201600,6,11,2,12,1,6,10,0] [0],.corner [1,72057594037927936,4,2,1,6,0,0] [0]],[0,1,-6,-5439393586742557,0,-2,219301370312881648,2,0,-2,219301370312881648,-1,66026219018932111,0,0,3,0,-2,213995691998860318,-6,-2719696793371279,0,-2,215764251436867428,4,0,-2,215764251436867428,-3,219301370312881648,-6,-5439393586742557,0,-2,219301370312881648,4,0,-2,219301370312881648,-1,66026219018932111,-3,212227132560853208]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P449L83S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0449Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P449L59S1O0.localLedger,P449L59S1O0.packet,P449L59S1O0.box),(P449L59S5O0.localLedger,P449L59S5O0.packet,P449L59S5O0.box),(P449L83S0O0.localLedger,P449L83S0O0.packet,P449L83S0O0.box),(P449L83S1O0.localLedger,P449L83S1O0.packet,P449L83S1O0.box),(P449L83S2O0.localLedger,P449L83S2O0.packet,P449L83S2O0.box),(P449L83S3O0.localLedger,P449L83S3O0.packet,P449L83S3O0.box),(P449L83S4O0.localLedger,P449L83S4O0.packet,P449L83S4O0.box),(P449L83S5O0.localLedger,P449L83S5O0.packet,P449L83S5O0.box)]
private theorem batchOK_Part0449Block0000 : CropRoute.batchPackets batchRows_Part0449Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P449L59S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0449Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0449Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P449L59S1O0
namespace FifthStrict.CloudRoute.Crop.P449L59S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0449Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0449Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P449L59S5O0
namespace FifthStrict.CloudRoute.Crop.P449L83S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0449Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0449Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P449L83S0O0
namespace FifthStrict.CloudRoute.Crop.P449L83S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0449Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0449Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P449L83S1O0
namespace FifthStrict.CloudRoute.Crop.P449L83S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0449Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0449Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P449L83S2O0
namespace FifthStrict.CloudRoute.Crop.P449L83S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0449Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0449Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P449L83S3O0
namespace FifthStrict.CloudRoute.Crop.P449L83S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0449Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0449Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P449L83S4O0
namespace FifthStrict.CloudRoute.Crop.P449L83S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0449Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0449Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P449L83S5O0
