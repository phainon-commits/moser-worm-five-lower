import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P663L203S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-24477271140341506,-23117422743655867),(-3229080932824647,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,12,9,1,4,0] [0],.corner [1,72057594037927936,5,2,12,1,5,0,0] [0],.corner [1,72057594037927936,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,7,2,7,12,1,4,5,0,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,2,12,1,8,5,0,1,1,0] [0],.corner [1,72057594037927936,5,2,12,9,5,0,0] [0],.land 663 203 0 0],[0,1,2,1,2,3,4,-7,3374579986994000,2,-4,-23797346941998687,-5,-2690900777353873,-3,222838489188895868,-1,12969435878718806,5,-8,5439393586742556,0,-6,-16318180760227671,-3,219301370312881648,0,-2,332489174345336692,-2,325414936593308252,6,-9,1765222263032855,5,-7,6749159973988000]⟩
def localLedger : Ledger := fun key => if key = (663,203,0,0) then some [(11790396253380733,14148475504056880),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-24477271140341506,-23117422743655867),(-3229080932824647,-2152720621883098),(-21757574346970227,-10878787173485114),(0,6749159973988000),(0,10878787173485113),(1765222263032855,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P663L203S0O0
namespace FifthStrict.CloudRoute.Crop.P663L203S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,12,9,1,10,0] [0],.corner [1,72057594037927936,5,2,12,9,5,0,0] [6,9,8,0,0,0,0]],[0,1,-3,212227132560853208]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P663L203S1O0
namespace FifthStrict.CloudRoute.Crop.P663L203S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,3,1,4,0,0] [0],.corner [2,59754905602477312,5,2,3,1,4,0,0,12302688435450624,6,2,12,1,5,4,0,0] [0],.corner [1,72057594037927936,5,2,12,1,4,0,0] [0],.corner [1,72057594037927936,9,2,7,12,1,9,8,5,4,0,2,1,5,1,1,12,1,0,2,0,3,1,1,5,1,0,0] [0]],[0,1,-1,11790396253380733,0,0,2,0,-4,-23117422743655867,2,0,-4,-23117422743655867,-2,332489174345336692,-5,-3229080932824647,-1,11790396253380733,-2,325414936593308252,3,-3,212227132560853208]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P663L203S2O0
namespace FifthStrict.CloudRoute.Crop.P663L203S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,1,9,10,11,0] [0],.corner [1,72057594037927936,5,2,1,9,10,0,0] [0]],[0,1,-3,212227132560853208]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P663L203S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0663Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P663L203S0O0.localLedger,P663L203S0O0.packet,P663L203S0O0.box),(P663L203S1O0.localLedger,P663L203S1O0.packet,P663L203S1O0.box),(P663L203S2O0.localLedger,P663L203S2O0.packet,P663L203S2O0.box),(P663L203S3O0.localLedger,P663L203S3O0.packet,P663L203S3O0.box)]
private theorem batchOK_Part0663Block0000 : CropRoute.batchPackets batchRows_Part0663Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P663L203S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0663Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0663Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P663L203S0O0
namespace FifthStrict.CloudRoute.Crop.P663L203S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0663Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0663Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P663L203S1O0
namespace FifthStrict.CloudRoute.Crop.P663L203S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0663Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0663Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P663L203S2O0
namespace FifthStrict.CloudRoute.Crop.P663L203S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0663Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0663Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P663L203S3O0
