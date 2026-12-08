import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P13L799S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,10,1,4,7,8,2,1,4,1,1,10,1,0,0] [5,0,1,10,0,6,12,0,8,0,0,0,0],.corner [1,72057594037927936,7,9,2,1,6,4,7,8,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,9,2,10,1,6,4,7,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,6,4,7,8,2,0,3,1,1,2,1,0,0] [6,5,0,0,0],.corner [1,72057594037927936,7,8,9,2,10,1,4,7,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,8,9,2,10,1,4,7,8,0,2,1,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,8,9,2,10,1,6,4,7,8,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,9,2,10,1,4,7,8,2,1,4,1,1,10,1,0,0] [0]],[0,1,2,3,4,5,6,-7,10763603109415485,-6,-19037877553598949,-5,5919981710178516,-8,-8159090380113836,-5,5381801554707742,7,-1,17685594380071100,8,-4,-13598483966856393,-2,102576447404412383]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L799S12O0
namespace FifthStrict.CloudRoute.Crop.P13L799S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,1,6,4,7,8,2,1,4,1,1,1,1,0,0] [6,5,0,2,0,1,0,0,0],.corner [1,72057594037927936,7,9,2,10,1,6,4,7,2,0,4,1,1,2,1,0,0] [0]],[0,1,-2,109650685156440823]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L799S13O0
namespace FifthStrict.CloudRoute.Crop.P13L799S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 13 799 15 0,.corner [1,72057594037927936,8,9,2,10,1,6,4,7,12,2,0,4,1,1,2,1,0,0] [0]],[0,1,-7,12073591434050566]⟩
def localLedger : Ledger := fun key => if key = (13,799,15,0) then some [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12073591434050566),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P13L799S15O0
namespace FifthStrict.CloudRoute.Crop.P13L804S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,4,12,0] [0],.corner [1,72057594037927936,5,9,5,1,4,0,0] [0]],[0,0,1,-8,-8159090380113836,-2,109650685156440823]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L804S0O0
namespace FifthStrict.CloudRoute.Crop.P13L804S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,5,1,4,12,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,2,5,1,4,12,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,9,2,5,1,4,0,2,2,5,1,1,1,1,0,0] [0]],[0,1,2,-8,-8159090380113836,-2,109650685156440823]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L804S1O0
namespace FifthStrict.CloudRoute.Crop.P13L804S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,6996342021120065),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,5,1,4,12,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,2,5,1,4,12,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,9,2,5,1,4,0,2,2,5,1,1,1,1,0,0] [0]],[0,1,2,-8,-8159090380113836,-2,109650685156440823]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L804S2O0
namespace FifthStrict.CloudRoute.Crop.P13L804S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,36631700289649664,4,0,2,1,4,0,35425893748278272,5,9,5,1,4,7,0] [6,0,9,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L804S3O0
namespace FifthStrict.CloudRoute.Crop.P13L804S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,5,1,4,12,1,4,0] [0],.land 13 804 4 0,.corner [1,72057594037927936,5,9,5,1,4,12,0] [6,0,9,0,8,0,2,10,0,12,0,0,0]],[0,1,-7,6194400086705038,2,-5,7630564861380233]⟩
def localLedger : Ledger := fun key => if key = (13,804,4,0) then some [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,7630564861380233),(-16318180760227671,-10878787173485114),(6194400086705038,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P13L804S4O0
namespace FifthStrict.CloudRoute.Crop.P13L831S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(3767261088295419,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,7,8,0] [0],.corner [1,72057594037927936,6,9,2,5,1,7,12,1,4,0] [0],.corner [1,72057594037927936,5,9,2,1,7,0,0] [0],.corner [1,72057594037927936,8,9,2,10,1,4,7,8,12,2,1,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,2,1,6,7,12,0] [0]],[0,1,2,-8,-8159090380113836,-6,-13598483966856393,3,4,2,-8,-8159090380113836,-6,-13598483966856393,-2,88427971900355503]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L831S0O0
namespace FifthStrict.CloudRoute.Crop.P13L831S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(3229080932824645,3767261088295419),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,7,12,0] [0],.corner [1,72057594037927936,5,9,2,1,7,8,0] [0],.corner [1,72057594037927936,6,9,2,1,6,7,12,0] [0],.corner [1,72057594037927936,5,9,2,1,7,0,0] [0]],[0,1,2,3,-8,-8159090380113836,-6,-13598483966856393,-2,88427971900355503]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L831S1O0
namespace FifthStrict.CloudRoute.Crop.P13L831S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,7,12,0] [0],.corner [1,72057594037927936,5,9,2,1,4,7,0] [0],.corner [1,72057594037927936,6,9,2,1,6,7,12,0] [6,9,0,2,0,8,5,0,0,0,0],.corner [1,72057594037927936,6,9,2,1,6,7,12,0] [0],.corner [1,72057594037927936,5,9,2,1,7,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,9,2,1,6,4,7,12,1,1,0] [0]],[0,1,2,3,4,-8,-8159090380113836,-5,3767261088295419,-6,-13598483966856393,-5,3229080932824645,5,-1,17685594380071100,6,-4,-8159090380113836,6,-2,95502209652383943]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L831S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0013Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P13L799S12O0.localLedger,P13L799S12O0.packet,P13L799S12O0.box),(P13L799S13O0.localLedger,P13L799S13O0.packet,P13L799S13O0.box),(P13L799S15O0.localLedger,P13L799S15O0.packet,P13L799S15O0.box),(P13L804S0O0.localLedger,P13L804S0O0.packet,P13L804S0O0.box),(P13L804S1O0.localLedger,P13L804S1O0.packet,P13L804S1O0.box),(P13L804S2O0.localLedger,P13L804S2O0.packet,P13L804S2O0.box),(P13L804S3O0.localLedger,P13L804S3O0.packet,P13L804S3O0.box),(P13L804S4O0.localLedger,P13L804S4O0.packet,P13L804S4O0.box),(P13L831S0O0.localLedger,P13L831S0O0.packet,P13L831S0O0.box),(P13L831S1O0.localLedger,P13L831S1O0.packet,P13L831S1O0.box),(P13L831S2O0.localLedger,P13L831S2O0.packet,P13L831S2O0.box)]
private theorem batchOK_Part0013Block0002 : CropRoute.batchPackets batchRows_Part0013Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P13L799S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L799S12O0
namespace FifthStrict.CloudRoute.Crop.P13L799S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L799S13O0
namespace FifthStrict.CloudRoute.Crop.P13L799S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L799S15O0
namespace FifthStrict.CloudRoute.Crop.P13L804S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L804S0O0
namespace FifthStrict.CloudRoute.Crop.P13L804S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L804S1O0
namespace FifthStrict.CloudRoute.Crop.P13L804S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L804S2O0
namespace FifthStrict.CloudRoute.Crop.P13L804S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L804S3O0
namespace FifthStrict.CloudRoute.Crop.P13L804S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L804S4O0
namespace FifthStrict.CloudRoute.Crop.P13L831S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L831S0O0
namespace FifthStrict.CloudRoute.Crop.P13L831S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L831S1O0
namespace FifthStrict.CloudRoute.Crop.P13L831S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L831S2O0
