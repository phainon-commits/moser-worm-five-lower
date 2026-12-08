import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P272L683S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,679924198342819),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 272 683 0 0,.corner [1,72057594037927936,6,0,2,10,1,11,4,0] [0]],[0,1,-5,-4686038646835423]⟩
def localLedger : Ledger := fun key => if key = (272,683,0,0) then some [(64847179393594037,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-4686038646835423),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,679924198342819),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P272L683S0O0
namespace FifthStrict.CloudRoute.Crop.P272L709S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,11495636347046215),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,11,0] [0],.corner [4,49339998553204736,6,10,11,4,0,9,2,2,2,5,1,1,0,1,0,0,15870380911181568,6,1,11,4,0,9,2,2,2,5,1,1,0,1,0,0,292752582241024,5,0,2,1,11,4,0,6554461991300608,5,0,9,2,1,11,0] [0],.land 272 709 0 0],[0,1,1,2,1,-9,-3219614006119942,1,-7,-14735234666497216,-7,-16147983605413846,-6,-7663595341911279,-5,-14399849080231145,1,-4,-5939561199630502]⟩
def localLedger : Ledger := fun key => if key = (272,709,0,0) then some [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,11495636347046215),(-8159090380113836,-5939561199630502),(-14399849080231145,-12916323731298583),(-7663595341911279,-5439393586742557),(-16147983605413846,-14735234666497216),(0,1359848396685639),(-4305441243766195,-3219614006119942)] else (none)
end FifthStrict.CloudRoute.Crop.P272L709S0O0
namespace FifthStrict.CloudRoute.Crop.P272L709S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,11,0] [0],.land 272 709 1 0,.corner [4,49339998553204736,6,10,11,4,0,9,2,2,2,5,1,1,0,1,0,0,15870380911181568,6,1,11,4,0,9,2,2,2,5,1,1,0,1,0,0,292752582241024,5,0,2,1,11,4,0,6554461991300608,5,0,9,2,1,11,0] [0],.corner [4,49339998553204736,6,10,11,4,0,9,2,2,2,5,1,1,0,1,0,0,15870380911181568,6,1,11,4,0,9,2,2,2,5,1,1,0,1,0,0,292752582241024,5,0,2,1,11,4,0,6554461991300608,5,0,9,2,1,11,0] [12,0,0]],[0,1,2,-9,-1452286220189299,3,-7,-12942642767520935,-5,-16566422774568034]⟩
def localLedger : Ledger := fun key => if key = (272,709,1,0) then some [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-16566422774568034,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12942642767520935),(0,1359848396685639),(-4305441243766195,-1452286220189299)] else (none)
end FifthStrict.CloudRoute.Crop.P272L709S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0272Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P272L683S0O0.localLedger,P272L683S0O0.packet,P272L683S0O0.box),(P272L709S0O0.localLedger,P272L709S0O0.packet,P272L709S0O0.box),(P272L709S1O0.localLedger,P272L709S1O0.packet,P272L709S1O0.box)]
private theorem batchOK_Part0272Block0002 : CropRoute.batchPackets batchRows_Part0272Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P272L683S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0272Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0272Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P272L683S0O0
namespace FifthStrict.CloudRoute.Crop.P272L709S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0272Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0272Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P272L709S0O0
namespace FifthStrict.CloudRoute.Crop.P272L709S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0272Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0272Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P272L709S1O0
