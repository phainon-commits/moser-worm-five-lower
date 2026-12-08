import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P321L249S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 321 249 4 0,.corner [1,72057594037927936,7,0,9,2,10,1,5,6,2,1,5,1,1,2,1,0,0] [0]],[0,1,-7,-2380610689363388]⟩
def localLedger : Ledger := fun key => if key = (321,249,4,0) then some [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-4305441243766195,-2380610689363388),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P321L249S4O0
namespace FifthStrict.CloudRoute.Crop.P321L251S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(212227132560853208,213111412279856763),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,7,8,1,3,4,12,2,2,6,1,1,8,1,0,0] [0],.land 321 251 0 0],[0,1,-7,-7534312488992190]⟩
def localLedger : Ledger := fun key => if key = (321,251,0,0) then some [(60131020892241743,61310060517579817),(212227132560853208,213111412279856763),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-7534312488992190,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P321L251S0O0
namespace FifthStrict.CloudRoute.Crop.P321L310S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,1,3,11,4,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,0,9,8,2,1,3,4,6,2,0,4,1,1,9,1,0,0] [0],.land 321 310 0 0],[0,1,1,2,-9,-2373538957084507,-8,-4138970187140072,-7,-6264071853804371]⟩
def localLedger : Ledger := fun key => if key = (321,310,0,0) then some [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-6264071853804371,-4305441243766195),(-4138970187140072,0),(-2373538957084507,0)] else (none)
end FifthStrict.CloudRoute.Crop.P321L310S0O0
namespace FifthStrict.CloudRoute.Crop.P321L310S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,7,8,1,3,4,12,2,2,6,1,1,8,1,0,0] [0],.land 321 310 1 0],[0,1,-7,-7970394239470624]⟩
def localLedger : Ledger := fun key => if key = (321,310,1,0) then some [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-7970394239470624,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P321L310S1O0
namespace FifthStrict.CloudRoute.Crop.P321L310S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,7,8,1,3,4,12,2,2,6,1,1,8,1,0,0] [0],.land 321 310 2 0],[0,1,-7,-8366768652754458]⟩
def localLedger : Ledger := fun key => if key = (321,310,2,0) then some [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8366768652754458,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P321L310S2O0
namespace FifthStrict.CloudRoute.Crop.P321L310S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,8,2,1,3,4,6,12,2,2,6,1,1,2,1,0,2,2,5,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,0,9,8,1,3,4,12,2,2,5,1,1,1,1,0,0] [0],.land 321 310 3 0],[0,1,2,-7,-7671227682271776,-6,-4994312563344726]⟩
def localLedger : Ledger := fun key => if key = (321,310,3,0) then some [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-4994312563344726,0),(-7671227682271776,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P321L310S3O0
namespace FifthStrict.CloudRoute.Crop.P321L310S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 321 310 4 0,.corner [1,72057594037927936,6,0,9,2,1,5,6,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,-1060474493759946]⟩
def localLedger : Ledger := fun key => if key = (321,310,4,0) then some [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,-1060474493759946),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P321L310S4O0
namespace FifthStrict.CloudRoute.Crop.P321L315S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(198078657056796327,212227132560853208),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,8,2,1,6,0,0] [0],.corner [1,72057594037927936,8,9,8,2,1,3,4,6,12,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,9,9,8,2,10,1,3,4,6,0,2,0,4,1,1,8,1,0,2,1,4,1,1,4,1,0,0] [0],.land 321 315 0 0,.corner [1,72057594037927936,5,2,1,3,6,0,0] [0]],[0,1,2,3,-9,-7143638551972696,-8,-10651980852219153,4,-7,-3662508081538722,-6,-10447822953335253]⟩
def localLedger : Ledger := fun key => if key = (321,315,0,0) then some [(61310060517579817,63668139768255964),(198078657056796327,212227132560853208),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-10447822953335253,0),(-8610882487532389,-3662508081538722),(-10651980852219153,0),(-7143638551972696,0)] else (none)
end FifthStrict.CloudRoute.Crop.P321L315S0O0
namespace FifthStrict.CloudRoute.Crop.P321L315S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 321 315 1 0,.corner [1,72057594037927936,7,9,2,1,3,5,6,0,2,1,4,1,1,1,1,0,0] [0]],[0,1,-7,-138441373121309]⟩
def localLedger : Ledger := fun key => if key = (321,315,1,0) then some [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,-138441373121309),(-10878787173485114,0),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P321L315S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0321Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P321L249S4O0.localLedger,P321L249S4O0.packet,P321L249S4O0.box),(P321L251S0O0.localLedger,P321L251S0O0.packet,P321L251S0O0.box),(P321L310S0O0.localLedger,P321L310S0O0.packet,P321L310S0O0.box),(P321L310S1O0.localLedger,P321L310S1O0.packet,P321L310S1O0.box),(P321L310S2O0.localLedger,P321L310S2O0.packet,P321L310S2O0.box),(P321L310S3O0.localLedger,P321L310S3O0.packet,P321L310S3O0.box),(P321L310S4O0.localLedger,P321L310S4O0.packet,P321L310S4O0.box),(P321L315S0O0.localLedger,P321L315S0O0.packet,P321L315S0O0.box),(P321L315S1O0.localLedger,P321L315S1O0.packet,P321L315S1O0.box)]
private theorem batchOK_Part0321Block0002 : CropRoute.batchPackets batchRows_Part0321Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P321L249S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0321Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0321Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P321L249S4O0
namespace FifthStrict.CloudRoute.Crop.P321L251S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0321Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0321Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P321L251S0O0
namespace FifthStrict.CloudRoute.Crop.P321L310S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0321Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0321Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P321L310S0O0
namespace FifthStrict.CloudRoute.Crop.P321L310S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0321Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0321Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P321L310S1O0
namespace FifthStrict.CloudRoute.Crop.P321L310S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0321Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0321Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P321L310S2O0
namespace FifthStrict.CloudRoute.Crop.P321L310S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0321Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0321Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P321L310S3O0
namespace FifthStrict.CloudRoute.Crop.P321L310S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0321Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0321Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P321L310S4O0
namespace FifthStrict.CloudRoute.Crop.P321L315S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0321Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0321Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P321L315S0O0
namespace FifthStrict.CloudRoute.Crop.P321L315S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0321Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0321Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P321L315S1O0
