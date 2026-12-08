import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P139L353S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(0,14148475504056880),(198078657056796327,212227132560853208),(-24477271140341506,-23117422743655867),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,0,2,6,1,0] [0],.corner [1,72057594037927936,7,4,0,2,12,1,7,10,1,1,0] [0],.land 139 353 0 0,.corner [1,72057594037927936,7,4,0,2,6,12,1,10,0] [0],.corner [1,72057594037927936,5,4,2,12,1,10,0] [0]],[0,1,2,3,-9,5534998881936140,-9,3010243460883339,4,-8,-5485418213206461,-7,-2452199188464130]⟩
def localLedger : Ledger := fun key => if key = (139,353,0,0) then some [(61310060517579817,63668139768255964),(0,14148475504056880),(198078657056796327,212227132560853208),(-24477271140341506,-23117422743655867),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(-2452199188464130,0),(-10878787173485114,-5485418213206461),(3010243460883339,5534998881936140)] else (none)
end FifthStrict.CloudRoute.Crop.P139L353S0O0
namespace FifthStrict.CloudRoute.Crop.P139L353S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(0,14148475504056880),(198078657056796327,212227132560853208),(-24477271140341506,-23117422743655867),(2152720621883097,3229080932824645),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,5,6,1,0] [0],.corner [1,72057594037927936,8,4,0,5,2,12,1,3,10,2,1,5,1,1,5,1,0,0] [0],.land 139 353 1 0,.corner [1,72057594037927936,8,4,0,5,2,6,12,1,10,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,4,0,5,2,12,1,10,2,1,4,1,1,5,1,0,0] [0]],[0,1,2,3,-9,5539422497634128,-9,3010029449829046,4,-8,-5475520382089412,-7,-3899055148366731]⟩
def localLedger : Ledger := fun key => if key = (139,353,1,0) then some [(61310060517579817,63668139768255964),(0,14148475504056880),(198078657056796327,212227132560853208),(-24477271140341506,-23117422743655867),(2152720621883097,3229080932824645),(-21757574346970227,-16318180760227671),(-3899055148366731,0),(-10878787173485114,-5475520382089412),(3010029449829046,5539422497634128)] else (none)
end FifthStrict.CloudRoute.Crop.P139L353S1O0
namespace FifthStrict.CloudRoute.Crop.P139L353S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,5,6,12,1,10,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,4,0,5,6,12,1,10,2,1,4,1,1,5,1,0,0] [6,0,12,0,10,9,0,0,0],.corner [1,72057594037927936,5,4,2,12,1,10,0] [0],.corner [1,72057594037927936,5,4,0,2,1,3,0] [0],.corner [1,72057594037927936,6,4,0,5,12,1,10,2,1,4,1,1,5,1,0,0] [6,0,0]],[0,1,2,3,-4,-23117422743655867,-6,-16318180760227671,3,-5,3229080932824645,3,-1,63668139768255964,4,2,-6,-16318180760227671,3,-5,3229080932824645,3,-1,63668139768255964,-2,7074237752028440,-3,205152894808824767]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P139L353S2O0
namespace FifthStrict.CloudRoute.Crop.P139L353S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,5,6,12,1,10,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,4,5,12,1,7,0] [0],.land 139 353 3 0,.corner [1,72057594037927936,5,4,0,5,1,10,0] [0]],[0,1,2,3,-9,7295319066846594,-9,855206907927863,-7,-5326926093968159]⟩
def localLedger : Ledger := fun key => if key = (139,353,3,0) then some [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326926093968159,0),(-10878787173485114,-5439393586742557),(855206907927863,7295319066846594)] else (none)
end FifthStrict.CloudRoute.Crop.P139L353S3O0
namespace FifthStrict.CloudRoute.Crop.P139L353S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,5,6,1,3,4,2,1,4,1,1,6,1,0,0] [0],.land 139 353 4 0],[0,1,-7,-5660435300485484]⟩
def localLedger : Ledger := fun key => if key = (139,353,4,0) then some [(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5660435300485484,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P139L353S4O0
namespace FifthStrict.CloudRoute.Crop.P139L353S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,5,6,1,3,1,3,0] [0],.land 139 353 5 0],[0,1,-7,-5660407918599749]⟩
def localLedger : Ledger := fun key => if key = (139,353,5,0) then some [(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5660407918599749,0),(-5439393586742557,0),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P139L353S5O0
namespace FifthStrict.CloudRoute.Crop.P139L353S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,5,6,1,3,4,0] [0],.land 139 353 6 0],[0,1,-7,-5326943387790728]⟩
def localLedger : Ledger := fun key => if key = (139,353,6,0) then some [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326943387790728,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P139L353S6O0
namespace FifthStrict.CloudRoute.Crop.P139L353S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,5,6,1,3,1,5,0] [0],.land 139 353 7 0],[0,1,-7,-5326900153234306]⟩
def localLedger : Ledger := fun key => if key = (139,353,7,0) then some [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326900153234306,0),(-5439393586742557,0),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P139L353S7O0
namespace FifthStrict.CloudRoute.Crop.P139L353S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,2,5,12,1,10,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,11,0,2,5,12,1,3,10,2,0,4,1,1,0,1,0,0] [6,0,10,0,12,0,0]],[0,1,-3,205152894808824767]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P139L353S8O0
namespace FifthStrict.CloudRoute.Crop.P139L353S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,1,7,4,0] [0],.corner [1,72057594037927936,5,4,0,2,1,3,0] [0],.corner [1,72057594037927936,5,0,5,1,3,4,0] [0],.corner [1,72057594037927936,5,11,5,1,7,4,0] [0]],[0,1,-5,3229080932824645,1,-1,63668139768255964,2,-2,35371188760142201,3,1,-5,3229080932824645,1,-1,63668139768255964,3,1,-1,63668139768255964,-2,35371188760142201,-3,219301370312881648]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P139L353S9O0
namespace FifthStrict.CloudRoute.Crop.P139L353S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,0,5,1,7,0] [0],.corner [1,72057594037927936,5,4,0,2,1,3,0] [0],.corner [1,72057594037927936,5,4,0,5,1,3,0] [0]],[0,1,-5,3229080932824645,1,-1,63668139768255964,2,-2,35371188760142201,0,1,-5,3229080932824645,1,-1,63668139768255964,2,-2,35371188760142201,-3,219301370312881648]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P139L353S10O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0139Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P139L353S0O0.localLedger,P139L353S0O0.packet,P139L353S0O0.box),(P139L353S1O0.localLedger,P139L353S1O0.packet,P139L353S1O0.box),(P139L353S2O0.localLedger,P139L353S2O0.packet,P139L353S2O0.box),(P139L353S3O0.localLedger,P139L353S3O0.packet,P139L353S3O0.box),(P139L353S4O0.localLedger,P139L353S4O0.packet,P139L353S4O0.box),(P139L353S5O0.localLedger,P139L353S5O0.packet,P139L353S5O0.box),(P139L353S6O0.localLedger,P139L353S6O0.packet,P139L353S6O0.box),(P139L353S7O0.localLedger,P139L353S7O0.packet,P139L353S7O0.box),(P139L353S8O0.localLedger,P139L353S8O0.packet,P139L353S8O0.box),(P139L353S9O0.localLedger,P139L353S9O0.packet,P139L353S9O0.box),(P139L353S10O0.localLedger,P139L353S10O0.packet,P139L353S10O0.box)]
private theorem batchOK_Part0139Block0000 : CropRoute.batchPackets batchRows_Part0139Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P139L353S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0139Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0139Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P139L353S0O0
namespace FifthStrict.CloudRoute.Crop.P139L353S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0139Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0139Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P139L353S1O0
namespace FifthStrict.CloudRoute.Crop.P139L353S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0139Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0139Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P139L353S2O0
namespace FifthStrict.CloudRoute.Crop.P139L353S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0139Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0139Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P139L353S3O0
namespace FifthStrict.CloudRoute.Crop.P139L353S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0139Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0139Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P139L353S4O0
namespace FifthStrict.CloudRoute.Crop.P139L353S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0139Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0139Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P139L353S5O0
namespace FifthStrict.CloudRoute.Crop.P139L353S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0139Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0139Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P139L353S6O0
namespace FifthStrict.CloudRoute.Crop.P139L353S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0139Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0139Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P139L353S7O0
namespace FifthStrict.CloudRoute.Crop.P139L353S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0139Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0139Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P139L353S8O0
namespace FifthStrict.CloudRoute.Crop.P139L353S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0139Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0139Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P139L353S9O0
namespace FifthStrict.CloudRoute.Crop.P139L353S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0139Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0139Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P139L353S10O0
