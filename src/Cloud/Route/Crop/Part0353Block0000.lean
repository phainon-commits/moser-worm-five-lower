import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P353L117S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,1,3,4,2,0,3,1,1,9,1,0,0] [0],.land 353 117 1 0],[0,1,-7,-8484049592810590]⟩
def localLedger : Ledger := fun key => if key = (353,117,1,0) then some [(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-8484049592810590,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P353L117S1O0
namespace FifthStrict.CloudRoute.Crop.P353L117S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,5,6,2,0,3,1,1,9,1,0,0] [0],.land 353 117 4 0],[0,1,-5,-4123823680873299]⟩
def localLedger : Ledger := fun key => if key = (353,117,4,0) then some [(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-4123823680873299,-2152720621883098),(0,2719696793371278),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P353L117S4O0
namespace FifthStrict.CloudRoute.Crop.P353L117S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,5,6,2,0,3,1,1,9,1,0,0] [0],.land 353 117 5 0],[0,1,-5,-4123823680873299]⟩
def localLedger : Ledger := fun key => if key = (353,117,5,0) then some [(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-4123823680873299,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P353L117S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0353Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P353L117S1O0.localLedger,P353L117S1O0.packet,P353L117S1O0.box),(P353L117S4O0.localLedger,P353L117S4O0.packet,P353L117S4O0.box),(P353L117S5O0.localLedger,P353L117S5O0.packet,P353L117S5O0.box)]
private theorem batchOK_Part0353Block0000 : CropRoute.batchPackets batchRows_Part0353Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P353L117S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0353Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0353Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P353L117S1O0
namespace FifthStrict.CloudRoute.Crop.P353L117S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0353Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0353Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P353L117S4O0
namespace FifthStrict.CloudRoute.Crop.P353L117S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0353Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0353Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P353L117S5O0
