import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P10L198S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(3229080932824645,3767261088295419),(-19037877553598949,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,2,6,1,0] [0],.corner [1,72057594037927936,8,4,9,2,5,6,1,11,7,2,0,4,1,1,9,1,0,0] [0]],[0,1,0,-3,3537118876014220,-2,10611356628042660]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P10L198S0O0
namespace FifthStrict.CloudRoute.Crop.P10L198S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(3229080932824645,3767261088295419),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,5,6,1,11,1,3,0] [0],.land 10 198 1 0],[0,1,-7,-2144516864801879]⟩
def localLedger : Ledger := fun key => if key = (10,198,1,0) then some [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(3229080932824645,3767261088295419),(-21757574346970227,-19037877553598949),(-2144516864801879,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P10L198S1O0
namespace FifthStrict.CloudRoute.Crop.P10L198S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2690900777353871,3229080932824645),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,5,6,1,11,1,3,0] [0],.land 10 198 2 0],[0,1,-7,-2521338449943522]⟩
def localLedger : Ledger := fun key => if key = (10,198,2,0) then some [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2690900777353871,3229080932824645),(-21757574346970227,-19037877553598949),(-2521338449943522,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P10L198S2O0
namespace FifthStrict.CloudRoute.Crop.P10L198S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2152720621883097,2690900777353871),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,5,6,1,11,1,3,0] [0],.land 10 198 3 0],[0,1,-7,-2886003918970966]⟩
def localLedger : Ledger := fun key => if key = (10,198,3,0) then some [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2152720621883097,2690900777353871),(-21757574346970227,-19037877553598949),(-2886003918970966,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P10L198S3O0
namespace FifthStrict.CloudRoute.Crop.P10L198S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,6,1,11,4,1,2,0] [0],.land 10 198 4 0],[0,1,-7,-3962021235764894]⟩
def localLedger : Ledger := fun key => if key = (10,198,4,0) then some [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-3962021235764894,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P10L198S4O0
namespace FifthStrict.CloudRoute.Crop.P10L236S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,62489100142917890),(7074237752028440,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,5,6,1,11,1,3,0] [0],.land 10 236 0 0],[0,1,-7,-4010118238633330]⟩
def localLedger : Ledger := fun key => if key = (10,236,0,0) then some [(61310060517579817,62489100142917890),(7074237752028440,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-21757574346970227,-16318180760227671),(-4010118238633330,0),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P10L236S0O0
namespace FifthStrict.CloudRoute.Crop.P10L236S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,62489100142917890),(0,7074237752028440),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,5,2,6,1,11,2,0,4,1,1,0,1,0,0] [0],.land 10 236 1 0],[0,1,-7,-2958931248168931]⟩
def localLedger : Ledger := fun key => if key = (10,236,1,0) then some [(61310060517579817,62489100142917890),(0,7074237752028440),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-21757574346970227,-16318180760227671),(-2958931248168931,0),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P10L236S1O0
namespace FifthStrict.CloudRoute.Crop.P10L236S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,5,6,1,11,1,3,0] [0],.land 10 236 2 0],[0,1,-7,-4275040865417533]⟩
def localLedger : Ledger := fun key => if key = (10,236,2,0) then some [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4275040865417533,0),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P10L236S2O0
namespace FifthStrict.CloudRoute.Crop.P10L237S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,5,6,1,11,3,2,2,5,1,1,1,1,0,0] [0],.land 10 237 2 0,.corner [2,64303548797150976,5,4,0,2,1,3,0,7754045240776960,4,4,2,1,3,0] [0]],[0,1,-7,-7710979695174680,2,-5,4165808038039498]⟩
def localLedger : Ledger := fun key => if key = (10,237,2,0) then some [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4165808038039498),(-21757574346970227,-16318180760227671),(-7710979695174680,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P10L237S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0010Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P10L198S0O0.localLedger,P10L198S0O0.packet,P10L198S0O0.box),(P10L198S1O0.localLedger,P10L198S1O0.packet,P10L198S1O0.box),(P10L198S2O0.localLedger,P10L198S2O0.packet,P10L198S2O0.box),(P10L198S3O0.localLedger,P10L198S3O0.packet,P10L198S3O0.box),(P10L198S4O0.localLedger,P10L198S4O0.packet,P10L198S4O0.box),(P10L236S0O0.localLedger,P10L236S0O0.packet,P10L236S0O0.box),(P10L236S1O0.localLedger,P10L236S1O0.packet,P10L236S1O0.box),(P10L236S2O0.localLedger,P10L236S2O0.packet,P10L236S2O0.box),(P10L237S2O0.localLedger,P10L237S2O0.packet,P10L237S2O0.box)]
private theorem batchOK_Part0010Block0000 : CropRoute.batchPackets batchRows_Part0010Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P10L198S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0010Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0010Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P10L198S0O0
namespace FifthStrict.CloudRoute.Crop.P10L198S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0010Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0010Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P10L198S1O0
namespace FifthStrict.CloudRoute.Crop.P10L198S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0010Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0010Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P10L198S2O0
namespace FifthStrict.CloudRoute.Crop.P10L198S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0010Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0010Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P10L198S3O0
namespace FifthStrict.CloudRoute.Crop.P10L198S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0010Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0010Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P10L198S4O0
namespace FifthStrict.CloudRoute.Crop.P10L236S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0010Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0010Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P10L236S0O0
namespace FifthStrict.CloudRoute.Crop.P10L236S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0010Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0010Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P10L236S1O0
namespace FifthStrict.CloudRoute.Crop.P10L236S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0010Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0010Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P10L236S2O0
namespace FifthStrict.CloudRoute.Crop.P10L237S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0010Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0010Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P10L237S2O0
