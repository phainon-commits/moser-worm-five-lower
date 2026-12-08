import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P273L80S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,0),(-3767261088295421,-3229080932824647),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,10,1,4,0] [0],.corner [1,72057594037927936,8,0,7,8,2,10,1,4,6,2,0,4,1,1,7,1,0,0] [0],.land 273 80 0 0],[0,1,2,-9,-4069326522502414,-7,-6533038352765983]⟩
def localLedger : Ledger := fun key => if key = (273,80,0,0) then some [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,0),(-3767261088295421,-3229080932824647),(-16318180760227671,-10878787173485114),(-6533038352765983,-4305441243766195),(0,2719696793371278),(-4069326522502414,0)] else (none)
end FifthStrict.CloudRoute.Crop.P273L80S0O0
namespace FifthStrict.CloudRoute.Crop.P273L80S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-3767261088295421),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,10,1,4,0] [0],.land 273 80 1 0],[0,1,-7,-7081522023608241]⟩
def localLedger : Ledger := fun key => if key = (273,80,1,0) then some [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-3767261088295421),(-16318180760227671,-10878787173485114),(-7081522023608241,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P273L80S1O0
namespace FifthStrict.CloudRoute.Crop.P273L80S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,8,10,1,11,4,2,0,3,1,1,7,1,0,0] [0],.land 273 80 2 0],[0,1,-7,-7221052186975464]⟩
def localLedger : Ledger := fun key => if key = (273,80,2,0) then some [(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-7221052186975464,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P273L80S2O0
namespace FifthStrict.CloudRoute.Crop.P273L88S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,0),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,10,1,4,0] [0],.land 273 88 1 0],[0,1,-7,-8314299195079801]⟩
def localLedger : Ledger := fun key => if key = (273,88,1,0) then some [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,0),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-8314299195079801,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P273L88S1O0
namespace FifthStrict.CloudRoute.Crop.P273L88S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,7,2,8,10,1,11,4,2,0,4,1,1,7,1,0,0] [0],.land 273 88 6 0],[0,1,-7,-8423547154552584]⟩
def localLedger : Ledger := fun key => if key = (273,88,6,0) then some [(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P273L88S6O0
namespace FifthStrict.CloudRoute.Crop.P273L88S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(219301370312881648,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,7,2,8,10,1,11,4,2,0,4,1,1,7,1,0,0] [0],.land 273 88 7 0],[0,1,-7,-8299172144363418]⟩
def localLedger : Ledger := fun key => if key = (273,88,7,0) then some [(56593902016227524,58951981266903670),(219301370312881648,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8299172144363418,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P273L88S7O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0273Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P273L80S0O0.localLedger,P273L80S0O0.packet,P273L80S0O0.box),(P273L80S1O0.localLedger,P273L80S1O0.packet,P273L80S1O0.box),(P273L80S2O0.localLedger,P273L80S2O0.packet,P273L80S2O0.box),(P273L88S1O0.localLedger,P273L88S1O0.packet,P273L88S1O0.box),(P273L88S6O0.localLedger,P273L88S6O0.packet,P273L88S6O0.box),(P273L88S7O0.localLedger,P273L88S7O0.packet,P273L88S7O0.box)]
private theorem batchOK_Part0273Block0000 : CropRoute.batchPackets batchRows_Part0273Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P273L80S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0273Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0273Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P273L80S0O0
namespace FifthStrict.CloudRoute.Crop.P273L80S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0273Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0273Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P273L80S1O0
namespace FifthStrict.CloudRoute.Crop.P273L80S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0273Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0273Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P273L80S2O0
namespace FifthStrict.CloudRoute.Crop.P273L88S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0273Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0273Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P273L88S1O0
namespace FifthStrict.CloudRoute.Crop.P273L88S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0273Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0273Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P273L88S6O0
namespace FifthStrict.CloudRoute.Crop.P273L88S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0273Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0273Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P273L88S7O0
