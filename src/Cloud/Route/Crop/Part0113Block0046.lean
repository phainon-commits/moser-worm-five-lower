import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P113L6187S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 113 6187 3 0,.corner [1,72057594037927936,7,0,9,2,5,10,11,7,1,6,0] [0]],[0,1,-7,-4939238944221537]⟩
def localLedger : Ledger := fun key => if key = (113,6187,3,0) then some [(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4939238944221537),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P113L6187S3O0
namespace FifthStrict.CloudRoute.Crop.P113L6626S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [4,2458468519245824,7,4,0,9,5,10,1,3,0,47379500594459904,5,0,2,5,3,4,0,21790035933363456,6,0,5,10,11,7,4,2,1,4,1,1,10,1,0,0,429588990858752,7,4,0,9,2,5,10,3,2,1,5,1,1,9,1,0,0] [0],.land 113 6626 1 0],[0,1,-7,-13191729296863424]⟩
def localLedger : Ledger := fun key => if key = (113,6626,1,0) then some [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13191729296863424,-12916323731298583),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L6626S1O0
namespace FifthStrict.CloudRoute.Crop.P113L6626S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [4,2458468519245824,7,4,0,9,5,10,1,3,0,47379500594459904,5,0,2,5,3,4,0,21790035933363456,6,0,5,10,11,7,4,2,1,4,1,1,10,1,0,0,429588990858752,7,4,0,9,2,5,10,3,2,1,5,1,1,9,1,0,0] [0],.land 113 6626 2 0],[0,1,-7,-13191729296863424]⟩
def localLedger : Ledger := fun key => if key = (113,6626,2,0) then some [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13191729296863424,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P113L6626S2O0
namespace FifthStrict.CloudRoute.Crop.P113L6652S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,3,11,7,4,12,2,1,4,1,1,3,1,0,0] [0],.corner [4,56495400576746240,6,3,7,4,0,2,5,2,0,3,1,1,7,1,0,0,7240230745547008,6,11,7,12,0,9,5,2,1,4,1,1,12,1,0,0,6675991587309824,5,0,5,11,3,7,0,1645971128324864,5,0,5,11,7,12,0] [0],.land 113 6652 3 0,.corner [1,72057594037927936,6,0,5,3,11,4,12,1,1,0] [0]],[0,1,-2,86659412462348393,2,1,-9,-399524050719231,-7,-12981871642291125,3,-4,21278926013965768]⟩
def localLedger : Ledger := fun key => if key = (113,6652,3,0) then some [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(20397725950284586,21278926013965768),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-12981871642291125,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,-399524050719231)] else (none)
end FifthStrict.CloudRoute.Crop.P113L6652S3O0
namespace FifthStrict.CloudRoute.Crop.P113L6652S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,3,11,4,0] [0],.land 113 6652 4 0],[0,1,-7,-13608029796626567]⟩
def localLedger : Ledger := fun key => if key = (113,6652,4,0) then some [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13608029796626567,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L6652S4O0
namespace FifthStrict.CloudRoute.Crop.P113L6655S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(84890853024341283,86659412462348393),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,5779355685913965),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 113 6655 0 0,.corner [1,72057594037927936,6,0,5,1,3,11,12,2,0,3,1,1,5,1,0,0] [0]],[0,1,-9,-246164593904250]⟩
def localLedger : Ledger := fun key => if key = (113,6655,0,0) then some [(74279496396298625,75458536021636699),(84890853024341283,86659412462348393),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,5779355685913965),(-2152720621883098,-246164593904250)] else (none)
end FifthStrict.CloudRoute.Crop.P113L6655S0O0
namespace FifthStrict.CloudRoute.Crop.P113L6655S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,26993889143282944,7,7,0,9,5,10,1,3,0,35361786590701824,5,0,5,3,7,12,0,9701918303943168,5,0,5,3,11,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P113L6655S2O0
namespace FifthStrict.CloudRoute.Crop.P113L6683S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(15638256561884849,16318180760227669),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [4,41277119809100032,5,0,2,5,3,4,0,893084878862336,5,0,5,11,4,12,0,14859320431727872,5,0,5,3,4,12,0,15028068918237696,5,0,5,3,11,4,0] [2,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P113L6683S4O0
namespace FifthStrict.CloudRoute.Crop.P113L6683S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(15638256561884849,16318180760227669),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,3,4,0] [0],.land 113 6683 5 0],[0,1,-7,-13545191971745792]⟩
def localLedger : Ledger := fun key => if key = (113,6683,5,0) then some [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(15638256561884849,16318180760227669),(-13545191971745792,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L6683S5O0
namespace FifthStrict.CloudRoute.Crop.P113L6700S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(75163776115302180,75458536021636699),(88427971900355503,90196531338362613),(8842797190035550,10611356628042660),(17678029156913308,19037877553598947),(-8072702332061615,-7803612254326228),(14958332363542030,15128313413127734),(-13723593964504745,-13454503886769358),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,2,5,11,7,4,12,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,2,5,3,4,0] [0],.corner [1,72057594037927936,8,0,9,8,2,5,11,4,12,2,1,5,1,1,8,1,0,0] [0]],[0,1,-5,-7938157293193922,2,-3,9727076909039105,1,-2,89312251619359058]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P113L6700S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0113Block0046 : List (Ledger × CropRoute.Packet × Box) := [(P113L6187S3O0.localLedger,P113L6187S3O0.packet,P113L6187S3O0.box),(P113L6626S1O0.localLedger,P113L6626S1O0.packet,P113L6626S1O0.box),(P113L6626S2O0.localLedger,P113L6626S2O0.packet,P113L6626S2O0.box),(P113L6652S3O0.localLedger,P113L6652S3O0.packet,P113L6652S3O0.box),(P113L6652S4O0.localLedger,P113L6652S4O0.packet,P113L6652S4O0.box),(P113L6655S0O0.localLedger,P113L6655S0O0.packet,P113L6655S0O0.box),(P113L6655S2O0.localLedger,P113L6655S2O0.packet,P113L6655S2O0.box),(P113L6683S4O0.localLedger,P113L6683S4O0.packet,P113L6683S4O0.box),(P113L6683S5O0.localLedger,P113L6683S5O0.packet,P113L6683S5O0.box),(P113L6700S0O0.localLedger,P113L6700S0O0.packet,P113L6700S0O0.box)]
private theorem batchOK_Part0113Block0046 : CropRoute.batchPackets batchRows_Part0113Block0046 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P113L6187S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0046 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0046 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L6187S3O0
namespace FifthStrict.CloudRoute.Crop.P113L6626S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0046 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0046 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L6626S1O0
namespace FifthStrict.CloudRoute.Crop.P113L6626S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0046 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0046 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L6626S2O0
namespace FifthStrict.CloudRoute.Crop.P113L6652S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0046 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0046 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L6652S3O0
namespace FifthStrict.CloudRoute.Crop.P113L6652S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0046 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0046 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L6652S4O0
namespace FifthStrict.CloudRoute.Crop.P113L6655S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0046 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0046 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L6655S0O0
namespace FifthStrict.CloudRoute.Crop.P113L6655S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0046 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0046 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L6655S2O0
namespace FifthStrict.CloudRoute.Crop.P113L6683S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0046 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0046 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L6683S4O0
namespace FifthStrict.CloudRoute.Crop.P113L6683S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0046 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0046 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L6683S5O0
namespace FifthStrict.CloudRoute.Crop.P113L6700S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0046 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0046 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L6700S0O0
