import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P627L865S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(323646377155301142,325414936593308252),(21222713256085320,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6119317785085375),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,1,3,11,4,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,6,0,2,1,3,11,5,0] [0],.corner [1,72057594037927936,4,0,7,11,5,0] [0],.corner [1,72057594037927936,6,0,2,1,3,11,5,2,0,3,1,1,2,1,0,0] [6,2,0,12,10,0,0,0,0],.corner [1,72057594037927936,5,0,2,1,11,5,0] [0]],[0,1,-7,-4305441243766195,2,-3,24759832132099540,2,-9,5381801554707742,3,-1,61310060517579817,4,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P627L865S0O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(21757574346970226,23117422743655865),(-4305441243766195,-2152720621883098),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,3,11,4,2,2,5,1,1,3,1,0,0] [0],.corner [3,14025883891994880,5,0,2,10,11,4,0,24455561647688704,5,0,9,2,3,4,0,33576148498244352,5,0,2,3,11,4,0] [0],.corner [1,72057594037927936,5,0,2,10,11,4,0] [0]],[0,1,2,-8,8159090380113834,-2,314803579965265592]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P627L1083S0O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,7,8,3,11,4,2,0,4,1,1,9,1,0,0] [0],.land 627 1083 1 0],[0,1,-7,-10761591261389947]⟩
def localLedger : Ledger := fun key => if key = (627,1083,1,0) then some [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-10761591261389947,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P627L1083S1O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,7,3,11,4,2,2,5,1,1,3,1,0,0] [0],.land 627 1083 2 0],[0,1,-7,-11550485006676586]⟩
def localLedger : Ledger := fun key => if key = (627,1083,2,0) then some [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-11550485006676586,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P627L1083S2O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [4,13922437430422272,5,0,2,10,11,4,0,22621483915531776,5,0,9,2,3,4,0,33805559467765504,5,0,2,3,11,4,0,1708113224208384,5,0,9,2,3,5,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P627L1083S3O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,3,11,5,0] [0],.land 627 1083 4 0,.corner [1,72057594037927936,6,0,9,2,3,11,5,2,2,5,1,1,3,1,0,0] [0]],[0,1,2,-7,-5940669445426806,-5,-4023464025625094]⟩
def localLedger : Ledger := fun key => if key = (627,1083,4,0) then some [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4023464025625094,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-5940669445426806),(5439393586742556,10878787173485113),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P627L1083S4O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 627 1083 5 0,.corner [1,72057594037927936,6,0,9,2,3,11,5,2,2,5,1,1,3,1,0,0] [0]],[0,1,-7,-4964853257174199]⟩
def localLedger : Ledger := fun key => if key = (627,1083,5,0) then some [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4964853257174199),(5439393586742556,10878787173485113),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P627L1083S5O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 627 1083 7 0,.corner [1,72057594037927936,7,0,9,2,7,3,11,5,2,2,6,1,1,7,1,0,0] [0]],[0,1,-7,-4768931541288835]⟩
def localLedger : Ledger := fun key => if key = (627,1083,7,0) then some [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,-4768931541288835),(5439393586742556,10878787173485113),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P627L1083S7O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0627Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P627L865S0O0.localLedger,P627L865S0O0.packet,P627L865S0O0.box),(P627L1083S0O0.localLedger,P627L1083S0O0.packet,P627L1083S0O0.box),(P627L1083S1O0.localLedger,P627L1083S1O0.packet,P627L1083S1O0.box),(P627L1083S2O0.localLedger,P627L1083S2O0.packet,P627L1083S2O0.box),(P627L1083S3O0.localLedger,P627L1083S3O0.packet,P627L1083S3O0.box),(P627L1083S4O0.localLedger,P627L1083S4O0.packet,P627L1083S4O0.box),(P627L1083S5O0.localLedger,P627L1083S5O0.packet,P627L1083S5O0.box),(P627L1083S7O0.localLedger,P627L1083S7O0.packet,P627L1083S7O0.box)]
private theorem batchOK_Part0627Block0001 : CropRoute.batchPackets batchRows_Part0627Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P627L865S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0627Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0627Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P627L865S0O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0627Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0627Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P627L1083S0O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0627Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0627Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P627L1083S1O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0627Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0627Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P627L1083S2O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0627Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0627Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P627L1083S3O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0627Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0627Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P627L1083S4O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0627Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0627Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P627L1083S5O0
namespace FifthStrict.CloudRoute.Crop.P627L1083S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0627Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0627Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P627L1083S7O0
