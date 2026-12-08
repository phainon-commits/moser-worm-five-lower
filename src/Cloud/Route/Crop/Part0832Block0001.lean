import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P832L869S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,1,12,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0],.corner [1,72057594037927936,7,0,6,2,1,11,4,12,1,1,0] [0]],[0,1,2,3,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,0,1,2,3,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,-2,343100530973379353]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P832L869S9O0
namespace FifthStrict.CloudRoute.Crop.P832L869S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,1,11,12,1,2,0] [0],.land 832 869 11 0],[0,1,-7,-12750447870399213]⟩
def localLedger : Ledger := fun key => if key = (832,869,11,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12750447870399213,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P832L869S11O0
namespace FifthStrict.CloudRoute.Crop.P832L869S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,1,12,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0],.corner [1,72057594037927936,7,0,6,2,1,11,4,12,1,1,0] [0],.corner [1,72057594037927936,7,0,6,2,1,11,8,12,1,2,0] [0]],[0,1,2,3,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,4,-2,350174768725407793]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P832L869S12O0
namespace FifthStrict.CloudRoute.Crop.P832L869S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,1,11,12,1,2,0] [0],.land 832 869 14 0],[0,1,-7,-12336492845322006]⟩
def localLedger : Ledger := fun key => if key = (832,869,14,0) then some [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12336492845322006,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P832L869S14O0
namespace FifthStrict.CloudRoute.Crop.P832L869S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,1,8,12,2,1,4,1,1,2,1,0,0] [0],.land 832 869 16 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0],.corner [1,72057594037927936,6,0,6,2,1,8,12,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,0,6,2,1,8,4,12,1,1,0] [0]],[0,1,2,-9,-299725724128582,3,-7,-10305631703020209,4,-5,-11142842947413040,-5,-12847544037213440]⟩
def localLedger : Ledger := fun key => if key = (832,869,16,0) then some [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-12847544037213440,-11142842947413040),(-5439393586742557,-2719696793371279),(-12916323731298583,-10305631703020209),(-2719696793371279,0),(-2152720621883098,-299725724128582)] else (none)
end FifthStrict.CloudRoute.Crop.P832L869S16O0
namespace FifthStrict.CloudRoute.Crop.P832L869S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 832 869 17 0,.corner [1,72057594037927936,6,0,6,2,1,8,12,1,3,0] [0]],[0,1,-7,-10562971709183801]⟩
def localLedger : Ledger := fun key => if key = (832,869,17,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-10562971709183801),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P832L869S17O0
namespace FifthStrict.CloudRoute.Crop.P832L869S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 832 869 18 0,.corner [1,72057594037927936,6,0,6,2,1,8,12,1,3,0] [0]],[0,1,-7,-9358369777557012]⟩
def localLedger : Ledger := fun key => if key = (832,869,18,0) then some [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-9358369777557012),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P832L869S18O0
namespace FifthStrict.CloudRoute.Crop.P832L875S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1883630544147711)]
def packet : CropRoute.Packet := ⟨#[.land 832 875 0 0,.corner [1,72057594037927936,8,0,9,6,2,1,8,5,12,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,-8873973410276147]⟩
def localLedger : Ledger := fun key => if key = (832,875,0,0) then some [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-10763603109415486,-8873973410276147),(-1359848396685640,0),(-2152720621883098,-1883630544147711)] else (none)
end FifthStrict.CloudRoute.Crop.P832L875S0O0
namespace FifthStrict.CloudRoute.Crop.P832L875S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.land 832 875 1 0,.corner [1,72057594037927936,6,0,9,2,1,5,12,1,3,0] [0]],[0,1,-7,-8691215175669631]⟩
def localLedger : Ledger := fun key => if key = (832,875,1,0) then some [(58951981266903670,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-10763603109415486,-8691215175669631),(-2719696793371279,0),(-2152720621883098,-1614540466412324)] else (none)
end FifthStrict.CloudRoute.Crop.P832L875S1O0
namespace FifthStrict.CloudRoute.Crop.P832L908S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 832 908 2 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-4785336893723450]⟩
def localLedger : Ledger := fun key => if key = (832,908,2,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4785336893723450),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P832L908S2O0
namespace FifthStrict.CloudRoute.Crop.P832L908S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 832 908 3 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-4857652453948033]⟩
def localLedger : Ledger := fun key => if key = (832,908,3,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4857652453948033),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P832L908S3O0
namespace FifthStrict.CloudRoute.Crop.P832L908S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 832 908 4 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-4857652453948033]⟩
def localLedger : Ledger := fun key => if key = (832,908,4,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4857652453948033),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P832L908S4O0
namespace FifthStrict.CloudRoute.Crop.P832L908S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 832 908 5 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-4567991013978728]⟩
def localLedger : Ledger := fun key => if key = (832,908,5,0) then some [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P832L908S5O0
namespace FifthStrict.CloudRoute.Crop.P832L908S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 832 908 6 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-4567991013978728]⟩
def localLedger : Ledger := fun key => if key = (832,908,6,0) then some [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P832L908S6O0
namespace FifthStrict.CloudRoute.Crop.P832L908S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 832 908 7 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-4640307294779252]⟩
def localLedger : Ledger := fun key => if key = (832,908,7,0) then some [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4640307294779252),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P832L908S7O0
namespace FifthStrict.CloudRoute.Crop.P832L908S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 832 908 8 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-4640307294779252]⟩
def localLedger : Ledger := fun key => if key = (832,908,8,0) then some [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4640307294779252),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P832L908S8O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0832Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P832L869S9O0.localLedger,P832L869S9O0.packet,P832L869S9O0.box),(P832L869S11O0.localLedger,P832L869S11O0.packet,P832L869S11O0.box),(P832L869S12O0.localLedger,P832L869S12O0.packet,P832L869S12O0.box),(P832L869S14O0.localLedger,P832L869S14O0.packet,P832L869S14O0.box),(P832L869S16O0.localLedger,P832L869S16O0.packet,P832L869S16O0.box),(P832L869S17O0.localLedger,P832L869S17O0.packet,P832L869S17O0.box),(P832L869S18O0.localLedger,P832L869S18O0.packet,P832L869S18O0.box),(P832L875S0O0.localLedger,P832L875S0O0.packet,P832L875S0O0.box),(P832L875S1O0.localLedger,P832L875S1O0.packet,P832L875S1O0.box),(P832L908S2O0.localLedger,P832L908S2O0.packet,P832L908S2O0.box),(P832L908S3O0.localLedger,P832L908S3O0.packet,P832L908S3O0.box),(P832L908S4O0.localLedger,P832L908S4O0.packet,P832L908S4O0.box),(P832L908S5O0.localLedger,P832L908S5O0.packet,P832L908S5O0.box),(P832L908S6O0.localLedger,P832L908S6O0.packet,P832L908S6O0.box),(P832L908S7O0.localLedger,P832L908S7O0.packet,P832L908S7O0.box),(P832L908S8O0.localLedger,P832L908S8O0.packet,P832L908S8O0.box)]
private theorem batchOK_Part0832Block0001 : CropRoute.batchPackets batchRows_Part0832Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P832L869S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L869S9O0
namespace FifthStrict.CloudRoute.Crop.P832L869S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L869S11O0
namespace FifthStrict.CloudRoute.Crop.P832L869S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L869S12O0
namespace FifthStrict.CloudRoute.Crop.P832L869S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L869S14O0
namespace FifthStrict.CloudRoute.Crop.P832L869S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L869S16O0
namespace FifthStrict.CloudRoute.Crop.P832L869S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L869S17O0
namespace FifthStrict.CloudRoute.Crop.P832L869S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L869S18O0
namespace FifthStrict.CloudRoute.Crop.P832L875S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L875S0O0
namespace FifthStrict.CloudRoute.Crop.P832L875S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L875S1O0
namespace FifthStrict.CloudRoute.Crop.P832L908S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L908S2O0
namespace FifthStrict.CloudRoute.Crop.P832L908S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L908S3O0
namespace FifthStrict.CloudRoute.Crop.P832L908S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L908S4O0
namespace FifthStrict.CloudRoute.Crop.P832L908S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L908S5O0
namespace FifthStrict.CloudRoute.Crop.P832L908S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L908S6O0
namespace FifthStrict.CloudRoute.Crop.P832L908S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L908S7O0
namespace FifthStrict.CloudRoute.Crop.P832L908S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0832Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0832Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P832L908S8O0
