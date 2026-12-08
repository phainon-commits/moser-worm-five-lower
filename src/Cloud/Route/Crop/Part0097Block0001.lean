import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P97L220S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(84890853024341283,86659412462348393),(0,14148475504056880),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,5,1,4,1,4,0] [0],.land 97 220 1 0],[0,1,-7,-15911245585961638]⟩
def localLedger : Ledger := fun key => if key = (97,220,1,0) then some [(66026219018932111,75458536021636699),(84890853024341283,86659412462348393),(0,14148475504056880),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-15911245585961638,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P97L220S1O0
namespace FifthStrict.CloudRoute.Crop.P97L220S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,9,5,1,0] [12,0,0],.land 97 220 3 0],[0,1,-7,-16504637711136153]⟩
def localLedger : Ledger := fun key => if key = (97,220,3,0) then some [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-16504637711136153,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P97L220S3O0
namespace FifthStrict.CloudRoute.Crop.P97L442S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,16318180760227669),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,1,4,12,2,1,5,1,1,8,1,0,0] [0],.land 97 442 0 0],[0,1,-7,-12696161840778860]⟩
def localLedger : Ledger := fun key => if key = (97,442,0,0) then some [(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,16318180760227669),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-12696161840778860,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P97L442S0O0
namespace FifthStrict.CloudRoute.Crop.P97L442S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,0,9,2,5,3,4,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,9,5,3,4,0] [0],.corner [1,72057594037927936,6,0,9,8,5,3,4,0] [0]],[0,1,2,-5,-5919981710178518,2,-3,3537118876014220,2,-5,-5381801554707744,-1,57772941641565597,3,-2,95502209652383943,2,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P97L442S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0097Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P97L220S1O0.localLedger,P97L220S1O0.packet,P97L220S1O0.box),(P97L220S3O0.localLedger,P97L220S3O0.packet,P97L220S3O0.box),(P97L442S0O0.localLedger,P97L442S0O0.packet,P97L442S0O0.box),(P97L442S2O0.localLedger,P97L442S2O0.packet,P97L442S2O0.box)]
private theorem batchOK_Part0097Block0001 : CropRoute.batchPackets batchRows_Part0097Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P97L220S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0097Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0097Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P97L220S1O0
namespace FifthStrict.CloudRoute.Crop.P97L220S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0097Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0097Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P97L220S3O0
namespace FifthStrict.CloudRoute.Crop.P97L442S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0097Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0097Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P97L442S0O0
namespace FifthStrict.CloudRoute.Crop.P97L442S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0097Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0097Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P97L442S2O0
