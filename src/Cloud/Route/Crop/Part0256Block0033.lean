import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L10364S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,10,1,4,0] [0],.land 256 10364 1 0],[0,1,-7,-11361957120515453]⟩
def localLedger : Ledger := fun key => if key = (256,10364,1,0) then some [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-10878787173485114,-8159090380113836),(-11361957120515453,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10364S1O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,5,1,4,0] [0],.land 256 10388 0 0],[0,1,-7,-11397131314469127]⟩
def localLedger : Ledger := fun key => if key = (256,10388,0,0) then some [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(-8159090380113836,-5439393586742557),(-11397131314469127,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10388S0O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,5,1,4,0] [0],.corner [2,46168927006687744,5,0,8,10,1,4,0,25888667031240192,5,0,8,5,1,4,0] [0],.corner [1,72057594037927936,6,0,8,10,1,11,4,2,1,4,1,1,10,1,0,0] [6,0,9,0,0]],[0,1,2,-3,3537118876014220,-2,152096111668611465]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L10388S1O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,5,1,4,0] [0],.land 256 10388 2 0],[0,1,-7,-11428679570290813]⟩
def localLedger : Ledger := fun key => if key = (256,10388,2,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-11428679570290813,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10388S2O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,10,1,4,0] [0],.land 256 10388 5 0],[0,1,-7,-12231764338147281]⟩
def localLedger : Ledger := fun key => if key = (256,10388,5,0) then some [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12231764338147281,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10388S5O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,10,1,4,0] [0],.land 256 10388 6 0],[0,1,-7,-12376858788926113]⟩
def localLedger : Ledger := fun key => if key = (256,10388,6,0) then some [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12376858788926113,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10388S6O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,4,12,1,1,0] [0],.land 256 10388 8 0],[0,1,-7,-12863667644455367]⟩
def localLedger : Ledger := fun key => if key = (256,10388,8,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12863667644455367,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10388S8O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,4,12,2,0,3,1,1,8,1,0,0] [0],.land 256 10388 9 0],[0,1,-7,-12377498660361169]⟩
def localLedger : Ledger := fun key => if key = (256,10388,9,0) then some [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12377498660361169,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10388S9O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,4,12,2,0,3,1,1,8,1,0,0] [0],.land 256 10388 10 0],[0,1,-7,-12377498660361169]⟩
def localLedger : Ledger := fun key => if key = (256,10388,10,0) then some [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12377498660361169,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10388S10O0
namespace FifthStrict.CloudRoute.Crop.P256L10589S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,1,11,12,4,1,1,0] [0],.land 256 10589 1 0],[0,1,-7,-16790794269731453]⟩
def localLedger : Ledger := fun key => if key = (256,10589,1,0) then some [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16790794269731453,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10589S1O0
namespace FifthStrict.CloudRoute.Crop.P256L10589S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,1,11,12,0] [0],.land 256 10589 5 0],[0,1,-7,-15883327591727583]⟩
def localLedger : Ledger := fun key => if key = (256,10589,5,0) then some [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15883327591727583,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10589S5O0
namespace FifthStrict.CloudRoute.Crop.P256L10589S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,12,0] [0],.land 256 10589 6 0],[0,1,-7,-16072231618529594]⟩
def localLedger : Ledger := fun key => if key = (256,10589,6,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-16072231618529594,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10589S6O0
namespace FifthStrict.CloudRoute.Crop.P256L10589S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,26856184785427200,7,2,10,1,11,12,4,0,2,0,3,1,1,10,1,0,0,45201409252500736,6,0,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,8,0,2,8,10,1,11,12,4,2,1,6,1,1,8,1,2,2,5,1,1,1,1,0,0,0] [6,0,0],.corner [1,72057594037927936,7,0,2,8,1,11,12,4,2,1,5,1,1,8,1,0,0] [10,0,0]],[0,1,0,-9,-1076360310941549,-1,63668139768255964,2,-2,166244587172668345]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L10589S7O0
namespace FifthStrict.CloudRoute.Crop.P256L11453S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [2,20924459157635072,5,4,2,10,1,6,0,51133134880292864,5,4,2,10,1,11,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L11453S2O0
namespace FifthStrict.CloudRoute.Crop.P256L11453S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,7,8,10,1,0] [0],.land 256 11453 3 0],[0,1,-7,-16039175197264694]⟩
def localLedger : Ledger := fun key => if key = (256,11453,3,0) then some [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-16039175197264694,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L11453S3O0
namespace FifthStrict.CloudRoute.Crop.P256L11453S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,2,8,5,10,1,2,0,3,1,1,2,1,0,0] [0],.land 256 11453 5 0],[0,1,-7,-16068333302692142]⟩
def localLedger : Ledger := fun key => if key = (256,11453,5,0) then some [(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-16068333302692142,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L11453S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0033 : List (Ledger × CropRoute.Packet × Box) := [(P256L10364S1O0.localLedger,P256L10364S1O0.packet,P256L10364S1O0.box),(P256L10388S0O0.localLedger,P256L10388S0O0.packet,P256L10388S0O0.box),(P256L10388S1O0.localLedger,P256L10388S1O0.packet,P256L10388S1O0.box),(P256L10388S2O0.localLedger,P256L10388S2O0.packet,P256L10388S2O0.box),(P256L10388S5O0.localLedger,P256L10388S5O0.packet,P256L10388S5O0.box),(P256L10388S6O0.localLedger,P256L10388S6O0.packet,P256L10388S6O0.box),(P256L10388S8O0.localLedger,P256L10388S8O0.packet,P256L10388S8O0.box),(P256L10388S9O0.localLedger,P256L10388S9O0.packet,P256L10388S9O0.box),(P256L10388S10O0.localLedger,P256L10388S10O0.packet,P256L10388S10O0.box),(P256L10589S1O0.localLedger,P256L10589S1O0.packet,P256L10589S1O0.box),(P256L10589S5O0.localLedger,P256L10589S5O0.packet,P256L10589S5O0.box),(P256L10589S6O0.localLedger,P256L10589S6O0.packet,P256L10589S6O0.box),(P256L10589S7O0.localLedger,P256L10589S7O0.packet,P256L10589S7O0.box),(P256L11453S2O0.localLedger,P256L11453S2O0.packet,P256L11453S2O0.box),(P256L11453S3O0.localLedger,P256L11453S3O0.packet,P256L11453S3O0.box),(P256L11453S5O0.localLedger,P256L11453S5O0.packet,P256L11453S5O0.box)]
private theorem batchOK_Part0256Block0033 : CropRoute.batchPackets batchRows_Part0256Block0033 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L10364S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10364S1O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10388S0O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10388S1O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10388S2O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10388S5O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10388S6O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10388S8O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10388S9O0
namespace FifthStrict.CloudRoute.Crop.P256L10388S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10388S10O0
namespace FifthStrict.CloudRoute.Crop.P256L10589S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10589S1O0
namespace FifthStrict.CloudRoute.Crop.P256L10589S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10589S5O0
namespace FifthStrict.CloudRoute.Crop.P256L10589S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10589S6O0
namespace FifthStrict.CloudRoute.Crop.P256L10589S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10589S7O0
namespace FifthStrict.CloudRoute.Crop.P256L11453S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L11453S2O0
namespace FifthStrict.CloudRoute.Crop.P256L11453S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L11453S3O0
namespace FifthStrict.CloudRoute.Crop.P256L11453S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0033 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0033 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L11453S5O0
