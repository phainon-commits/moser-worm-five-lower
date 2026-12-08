import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P866L140S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 866 140 1 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,0] [0]],[0,1,-7,-4311494081665380]⟩
def localLedger : Ledger := fun key => if key = (866,140,1,0) then some [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4311494081665380),(-2719696793371279,-1359848396685640),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P866L140S1O0
namespace FifthStrict.CloudRoute.Crop.P866L414S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 866 414 6 0,.corner [1,72057594037927936,6,0,2,7,1,8,12,0] [0]],[0,1,-7,-5286671839634810]⟩
def localLedger : Ledger := fun key => if key = (866,414,6,0) then some [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-5286671839634810),(-2719696793371279,-1359848396685640),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P866L414S6O0
namespace FifthStrict.CloudRoute.Crop.P866L527S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,538180155470774)]
def packet : CropRoute.Packet := ⟨#[.land 866 527 0 0,.corner [1,72057594037927936,8,0,9,2,1,3,8,5,12,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,-5212841628783549]⟩
def localLedger : Ledger := fun key => if key = (866,527,0,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-5212841628783549),(-1359848396685640,0),(0,538180155470774)] else (none)
end FifthStrict.CloudRoute.Crop.P866L527S0O0
namespace FifthStrict.CloudRoute.Crop.P866L538S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [3,38271434172068096,6,0,2,1,3,4,12,2,1,4,1,1,1,1,0,0,5216524645391104,5,0,2,3,11,12,0,28569635220468736,5,0,9,2,3,12,0] [10,0,0],.land 866 538 4 0],[0,1,-5,-7922957284163575]⟩
def localLedger : Ledger := fun key => if key = (866,538,4,0) then some [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-7922957284163575,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P866L538S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0866Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P866L140S1O0.localLedger,P866L140S1O0.packet,P866L140S1O0.box),(P866L414S6O0.localLedger,P866L414S6O0.packet,P866L414S6O0.box),(P866L527S0O0.localLedger,P866L527S0O0.packet,P866L527S0O0.box),(P866L538S4O0.localLedger,P866L538S4O0.packet,P866L538S4O0.box)]
private theorem batchOK_Part0866Block0000 : CropRoute.batchPackets batchRows_Part0866Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P866L140S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0866Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0866Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P866L140S1O0
namespace FifthStrict.CloudRoute.Crop.P866L414S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0866Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0866Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P866L414S6O0
namespace FifthStrict.CloudRoute.Crop.P866L527S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0866Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0866Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P866L527S0O0
namespace FifthStrict.CloudRoute.Crop.P866L538S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0866Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0866Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P866L538S4O0
