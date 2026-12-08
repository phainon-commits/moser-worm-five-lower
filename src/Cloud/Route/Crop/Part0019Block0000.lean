import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P19L95S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 19 95 3 0,.corner [1,72057594037927936,6,0,8,5,1,11,4,1,3,0] [0]],[0,1,-5,-375488519651940]⟩
def localLedger : Ledger := fun key => if key = (19,95,3,0) then some [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,-375488519651940),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P19L95S3O0
namespace FifthStrict.CloudRoute.Crop.P19L102S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-3229080932824647,-2690900777353873),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,1,11,7,12,2,1,5,1,1,5,1,0,0] [0],.land 19 102 3 0,.corner [1,72057594037927936,8,0,2,5,1,11,7,4,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,2,5,1,11,7,4,12,1,1,0] [0]],[0,1,2,-9,3183993775659174,3,-6,-6227927764634946,-5,-2906868195324648]⟩
def localLedger : Ledger := fun key => if key = (19,102,3,0) then some [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-2906868195324648,0),(-10878787173485114,-6227927764634946),(-3229080932824647,-2690900777353873),(0,2719696793371278),(0,3183993775659174)] else (none)
end FifthStrict.CloudRoute.Crop.P19L102S3O0
namespace FifthStrict.CloudRoute.Crop.P19L102S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,1,11,7,12,2,1,5,1,1,5,1,0,0] [0],.land 19 102 4 0,.corner [1,72057594037927936,8,0,2,5,1,11,7,4,12,2,0,4,1,1,2,1,0,0] [0]],[0,1,2,-9,3617706272445641,-5,-3523027637911387]⟩
def localLedger : Ledger := fun key => if key = (19,102,4,0) then some [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(0,2719696793371278),(0,3617706272445641)] else (none)
end FifthStrict.CloudRoute.Crop.P19L102S4O0
namespace FifthStrict.CloudRoute.Crop.P19L102S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-3767261088295421),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,1,11,7,12,2,1,5,1,1,5,1,0,0] [0],.land 19 102 5 0,.corner [1,72057594037927936,8,0,2,5,1,11,7,4,12,2,0,4,1,1,2,1,0,0] [0]],[0,1,2,-9,3983918818017079,-5,-4065096741732388]⟩
def localLedger : Ledger := fun key => if key = (19,102,5,0) then some [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4065096741732388,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-3767261088295421),(0,2719696793371278),(0,3983918818017079)] else (none)
end FifthStrict.CloudRoute.Crop.P19L102S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0019Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P19L95S3O0.localLedger,P19L95S3O0.packet,P19L95S3O0.box),(P19L102S3O0.localLedger,P19L102S3O0.packet,P19L102S3O0.box),(P19L102S4O0.localLedger,P19L102S4O0.packet,P19L102S4O0.box),(P19L102S5O0.localLedger,P19L102S5O0.packet,P19L102S5O0.box)]
private theorem batchOK_Part0019Block0000 : CropRoute.batchPackets batchRows_Part0019Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P19L95S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0019Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0019Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P19L95S3O0
namespace FifthStrict.CloudRoute.Crop.P19L102S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0019Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0019Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P19L102S3O0
namespace FifthStrict.CloudRoute.Crop.P19L102S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0019Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0019Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P19L102S4O0
namespace FifthStrict.CloudRoute.Crop.P19L102S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0019Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0019Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P19L102S5O0
