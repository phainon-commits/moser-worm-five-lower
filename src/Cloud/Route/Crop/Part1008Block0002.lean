import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P1008L3052S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(13598483966856391,14958332363542030),(-11301783264886261,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [2,45526450916881920,5,0,2,12,9,1,0,26531143121046016,6,2,12,9,1,10,0,0] [0],.corner [1,72057594037927936,8,0,11,2,7,12,9,1,8,2,0,4,1,1,11,1,0,0] [0],.land 1008 3052 0 0,.corner [1,72057594037927936,5,0,2,7,9,1,0] [0]],[0,0,1,2,-9,-8094618649288250,3,-6,15661439201254711,-5,-11186945797843955,-4,13772256259198407]⟩
def localLedger : Ledger := fun key => if key = (1008,3052,0,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(13772256259198407,14958332363542030),(-11186945797843955,-10763603109415486),(13598483966856391,15661439201254711),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-8094618649288250,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P1008L3052S0O0
namespace FifthStrict.CloudRoute.Crop.P1008L3053S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-11301783264886261,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [2,22350430596280320,6,2,12,9,1,10,0,0,49707163441647616,6,1,0,11,2,12,9,0] [0],.corner [1,72057594037927936,7,0,6,2,7,9,1,10,1,3,0] [0],.land 1008 3053 0 0,.corner [1,72057594037927936,5,0,2,7,9,1,0] [0]],[0,0,1,2,-7,-12902746639429957,3,-6,16094733043419817,-5,-11191061007039461,-4,15120575620981963]⟩
def localLedger : Ledger := fun key => if key = (1008,3053,0,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(15120575620981963,16318180760227669),(-11191061007039461,-10763603109415486),(13598483966856391,16094733043419817),(-12902746639429957,-10763603109415486),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P1008L3053S0O0
namespace FifthStrict.CloudRoute.Crop.P1008L3391S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(221069929750888758,222838489188895868),(21757574346970226,24477271140341504),(-11301783264886261,-10763603109415486),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.land 1008 3391 0 0,.corner [1,72057594037927936,6,0,11,2,3,8,5,1,3,0] [0]],[0,1,-7,-8718068158663806]⟩
def localLedger : Ledger := fun key => if key = (1008,3391,0,0) then some [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(221069929750888758,222838489188895868),(21757574346970226,24477271140341504),(-11301783264886261,-10763603109415486),(16318180760227669,19037877553598947),(-12916323731298583,-8718068158663806),(0,5439393586742556),(-8610882487532389,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P1008L3391S0O0
namespace FifthStrict.CloudRoute.Crop.P1008L3391S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(21757574346970226,24477271140341504),(-12916323731298583,-10763603109415486),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [4,61608482154261760,6,9,1,10,0,11,2,2,0,3,1,1,1,1,0,0,3179812479157504,5,0,6,2,3,5,0,5224555941833216,5,0,2,7,3,1,0,2044743462675456,5,0,6,2,3,8,0] [0],.land 1008 3391 1 0,.corner [1,72057594037927936,7,0,2,12,9,3,8,5,0] [0]],[0,1,2,-7,-9226855300950569,-5,-11797176341593253]⟩
def localLedger : Ledger := fun key => if key = (1008,3391,1,0) then some [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(21757574346970226,24477271140341504),(-11797176341593253,-10763603109415486),(16318180760227669,21757574346970226),(-12916323731298583,-9226855300950569),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P1008L3391S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part1008Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P1008L3052S0O0.localLedger,P1008L3052S0O0.packet,P1008L3052S0O0.box),(P1008L3053S0O0.localLedger,P1008L3053S0O0.packet,P1008L3053S0O0.box),(P1008L3391S0O0.localLedger,P1008L3391S0O0.packet,P1008L3391S0O0.box),(P1008L3391S1O0.localLedger,P1008L3391S1O0.packet,P1008L3391S1O0.box)]
private theorem batchOK_Part1008Block0002 : CropRoute.batchPackets batchRows_Part1008Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P1008L3052S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part1008Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part1008Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P1008L3052S0O0
namespace FifthStrict.CloudRoute.Crop.P1008L3053S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part1008Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part1008Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P1008L3053S0O0
namespace FifthStrict.CloudRoute.Crop.P1008L3391S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part1008Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part1008Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P1008L3391S0O0
namespace FifthStrict.CloudRoute.Crop.P1008L3391S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part1008Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part1008Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P1008L3391S1O0
