import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P1L1621S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(77816615272312842,84890853024341283),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-3399620991714099,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,1,3,4,12,1,1,0] [0],.land 1 1621 0 0],[0,1,-7,-7999413273741578]⟩
def localLedger : Ledger := fun key => if key = (1,1621,0,0) then some [(58951981266903670,61310060517579817),(77816615272312842,84890853024341283),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-7999413273741578,-4305441243766195),(-3399620991714099,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P1L1621S0O0
namespace FifthStrict.CloudRoute.Crop.P1L1629S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(0,7074237752028440),(-2719696793371279,0),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 1 1629 0 0,.corner [1,72057594037927936,6,0,9,2,1,7,12,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,-949644149522090]⟩
def localLedger : Ledger := fun key => if key = (1,1629,0,0) then some [(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(0,7074237752028440),(-2719696793371279,0),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-949644149522090),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P1L1629S0O0
namespace FifthStrict.CloudRoute.Crop.P1L1816S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,11,7,0] [0],.land 1 1816 1 0,.corner [3,15608805537424896,6,2,1,11,4,0,9,0,16102352489526016,5,0,9,2,1,4,0,40346436010977024,7,2,1,11,3,4,0,9,0] [0]],[0,1,2,-7,-1227691346484362,-5,-3978239238455010]⟩
def localLedger : Ledger := fun key => if key = (1,1816,1,0) then some [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-3978239238455010,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-1227691346484362),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P1L1816S1O0
namespace FifthStrict.CloudRoute.Crop.P1L1836S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,8842797190035550),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 1 1836 0 0,.corner [1,72057594037927936,6,0,9,2,1,7,4,1,3,0] [0]],[0,1,-7,-398897149651101]⟩
def localLedger : Ledger := fun key => if key = (1,1836,0,0) then some [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,8842797190035550),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,-398897149651101),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P1L1836S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0001Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P1L1621S0O0.localLedger,P1L1621S0O0.packet,P1L1621S0O0.box),(P1L1629S0O0.localLedger,P1L1629S0O0.packet,P1L1629S0O0.box),(P1L1816S1O0.localLedger,P1L1816S1O0.packet,P1L1816S1O0.box),(P1L1836S0O0.localLedger,P1L1836S0O0.packet,P1L1836S0O0.box)]
private theorem batchOK_Part0001Block0000 : CropRoute.batchPackets batchRows_Part0001Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P1L1621S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0001Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0001Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P1L1621S0O0
namespace FifthStrict.CloudRoute.Crop.P1L1629S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0001Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0001Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P1L1629S0O0
namespace FifthStrict.CloudRoute.Crop.P1L1816S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0001Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0001Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P1L1816S1O0
namespace FifthStrict.CloudRoute.Crop.P1L1836S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0001Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0001Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P1L1836S0O0
