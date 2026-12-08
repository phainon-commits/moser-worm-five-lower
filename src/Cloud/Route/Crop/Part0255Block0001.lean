import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P255L735S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(194541538180782106,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,12,3,10,0] [0],.corner [1,72057594037927936,5,0,12,9,7,10,0] [0]],[0,1,-6,10878787173485113,0,-2,14148475504056880]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P255L735S0O0
namespace FifthStrict.CloudRoute.Crop.P255L735S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(194541538180782106,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,12,3,10,0] [0],.corner [1,72057594037927936,5,0,12,9,7,10,0] [0]],[0,1,-6,10878787173485113,0,-2,14148475504056880]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P255L735S1O0
namespace FifthStrict.CloudRoute.Crop.P255L735S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(194541538180782106,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,12,3,10,0] [0],.corner [1,72057594037927936,5,0,12,9,7,10,0] [0]],[0,1,-6,10878787173485113,0,-2,14148475504056880]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P255L735S2O0
namespace FifthStrict.CloudRoute.Crop.P255L735S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(194541538180782106,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,9,3,4,0] [0],.corner [1,72057594037927936,7,0,2,12,9,1,7,4,2,0,4,1,1,2,1,0,0] [6,9,0,0,0]],[0,1,-6,10878787173485113,0,-2,14148475504056880]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P255L735S3O0
namespace FifthStrict.CloudRoute.Crop.P255L735S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,12,9,1,3,10,11,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,12,3,10,0] [0]],[0,1,-4,10878787173485113,0,1,-4,10878787173485113,-2,42445426512170641]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P255L735S4O0
namespace FifthStrict.CloudRoute.Crop.P255L735S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(17221764975064777,34443529950129554),(0,21757574346970226),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,12,9,7,8,0] [0]],[0,0,-2,42445426512170641]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P255L735S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0255Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P255L735S0O0.localLedger,P255L735S0O0.packet,P255L735S0O0.box),(P255L735S1O0.localLedger,P255L735S1O0.packet,P255L735S1O0.box),(P255L735S2O0.localLedger,P255L735S2O0.packet,P255L735S2O0.box),(P255L735S3O0.localLedger,P255L735S3O0.packet,P255L735S3O0.box),(P255L735S4O0.localLedger,P255L735S4O0.packet,P255L735S4O0.box),(P255L735S5O0.localLedger,P255L735S5O0.packet,P255L735S5O0.box)]
private theorem batchOK_Part0255Block0001 : CropRoute.batchPackets batchRows_Part0255Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P255L735S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0255Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0255Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P255L735S0O0
namespace FifthStrict.CloudRoute.Crop.P255L735S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0255Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0255Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P255L735S1O0
namespace FifthStrict.CloudRoute.Crop.P255L735S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0255Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0255Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P255L735S2O0
namespace FifthStrict.CloudRoute.Crop.P255L735S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0255Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0255Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P255L735S3O0
namespace FifthStrict.CloudRoute.Crop.P255L735S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0255Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0255Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P255L735S4O0
namespace FifthStrict.CloudRoute.Crop.P255L735S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0255Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0255Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P255L735S5O0
