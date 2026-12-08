import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P880L22872S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,11,1,0] [0],.land 880 22872 2 0],[0,1,-5,-10784031437325239]⟩
def localLedger : Ledger := fun key => if key = (880,22872,2,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-10784031437325239,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P880L22872S2O0
namespace FifthStrict.CloudRoute.Crop.P880L22880S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,11218749272656522),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,10,11,8,5,2,0,3,1,1,6,1,0,0] [6,5,0,2,0,10,0,0,0],.land 880 22880 0 0],[0,1,-5,-11273542452630915]⟩
def localLedger : Ledger := fun key => if key = (880,22880,0,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-11273542452630915,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,11218749272656522),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L22880S0O0
namespace FifthStrict.CloudRoute.Crop.P880L22880S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,10,11,5,2,0,3,1,1,2,1,0,0] [0],.land 880 22880 1 0,.corner [1,72057594037927936,7,0,2,7,10,11,8,5,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-7,-8859177103916399,-5,-11273624598288119]⟩
def localLedger : Ledger := fun key => if key = (880,22880,1,0) then some [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-11273624598288119,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8859177103916399),(10878787173485113,13598483966856391),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L22880S1O0
namespace FifthStrict.CloudRoute.Crop.P880L22880S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [4,34801608404969728,5,0,2,10,11,4,0,34443439617817600,5,0,2,10,11,3,0,638618120596736,4,0,2,10,11,0,2173927894543872,5,0,2,10,11,12,0] [9,1,0,10,0,0,0],.corner [4,34801608404969728,5,0,2,10,11,4,0,34443439617817600,5,0,2,10,11,3,0,638618120596736,4,0,2,10,11,0,2173927894543872,5,0,2,10,11,12,0] [0],.corner [2,69202341088414720,5,0,2,10,11,4,0,2855252949513216,4,0,2,10,11,0] [0],.corner [3,30301086283239680,5,0,2,10,11,4,0,35806443558772480,5,0,2,10,11,3,0,5950064195915776,4,0,2,10,11,0] [0],.corner [1,72057594037927936,7,0,2,7,10,11,5,12,2,0,3,1,1,2,1,0,0] [10,2,0,6,0,0,0],.corner [3,30136850468008960,5,0,2,10,11,4,0,35712324697673216,5,0,2,10,11,3,0,6208418872245760,4,0,2,10,11,0] [9,2,0,0,0],.corner [1,72057594037927936,7,0,2,7,10,11,1,8,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,10,11,12,2,0,3,1,1,2,1,0,0] [0],.corner [2,51743836696254720,5,0,2,10,11,3,0,20313757341673216,4,0,2,10,11,0] [0],.corner [1,72057594037927936,5,0,2,7,10,11,0] [0],.corner [1,72057594037927936,7,0,2,7,10,11,8,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,10,11,8,2,0,3,1,1,2,1,0,0] [0],.land 880 22880 2 0],[0,1,2,3,4,5,6,7,-9,-3229080932824647,-4,21587593297384521,-2,348406209287400683,8,-1,74869016208967662,9,-3,8842797190035550,-4,21417612247798816,-1,74279496396298625,-4,21077650148627406,10,-7,-10763603109415486,1,-8,11218749272656522,1,-8,11558711371827932,1,-8,12238635570170752,-1,73100456770960552,10,-6,19037877553598947,11,-2,350174768725407793,12,-5,-11273624598288119]⟩
def localLedger : Ledger := fun key => if key = (880,22880,2,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-11273624598288119,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L22880S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0880Block0040 : List (Ledger × CropRoute.Packet × Box) := [(P880L22872S2O0.localLedger,P880L22872S2O0.packet,P880L22872S2O0.box),(P880L22880S0O0.localLedger,P880L22880S0O0.packet,P880L22880S0O0.box),(P880L22880S1O0.localLedger,P880L22880S1O0.packet,P880L22880S1O0.box),(P880L22880S2O0.localLedger,P880L22880S2O0.packet,P880L22880S2O0.box)]
private theorem batchOK_Part0880Block0040 : CropRoute.batchPackets batchRows_Part0880Block0040 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P880L22872S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0040 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0040 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L22872S2O0
namespace FifthStrict.CloudRoute.Crop.P880L22880S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0040 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0040 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L22880S0O0
namespace FifthStrict.CloudRoute.Crop.P880L22880S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0040 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0040 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L22880S1O0
namespace FifthStrict.CloudRoute.Crop.P880L22880S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0040 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0040 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L22880S2O0
