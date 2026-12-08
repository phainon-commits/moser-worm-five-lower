import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P723L275S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 723 275 1 0,.corner [1,72057594037927936,8,0,6,7,12,1,3,4,10,2,0,4,1,1,6,1,0,0] [0]],[0,1,-5,-17080532090750]⟩
def localLedger : Ledger := fun key => if key = (723,275,1,0) then some [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,-17080532090750),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P723L275S1O0
namespace FifthStrict.CloudRoute.Crop.P723L275S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-8072702332061615),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 723 275 2 0,.corner [1,72057594037927936,8,0,6,7,12,1,3,4,10,2,0,4,1,1,6,1,0,0] [0]],[0,1,-5,-642061985915553]⟩
def localLedger : Ledger := fun key => if key = (723,275,2,0) then some [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,-642061985915553),(-5439393586742557,0),(-8610882487532389,-8072702332061615),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P723L275S2O0
namespace FifthStrict.CloudRoute.Crop.P723L326S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,0),(5439393586742556,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 723 326 0 0,.corner [1,72057594037927936,6,0,2,12,9,5,10,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-2343506793041378]⟩
def localLedger : Ledger := fun key => if key = (723,326,0,0) then some [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-2343506793041378),(5439393586742556,10878787173485113),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P723L326S0O0
namespace FifthStrict.CloudRoute.Crop.P723L459S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(320109258279286922,321877817717294032),(212227132560853208,226375608064910089),(0,5439393586742556),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,7,1,10,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,6,7,1,9,10,2,2,5,1,1,1,1,0,0] [0],.corner [2,55137971309978880,5,6,7,1,5,0,0,16919622727949056,4,0,2,1,5,0] [0],.corner [2,36028797018963968,4,0,2,1,5,0,36028797018963968,6,10,0,6,2,7,1,0] [0]],[0,1,2,3,-6,-679924198342820,-7,-12916323731298583,-3,219301370312881648]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P723L459S0O0
namespace FifthStrict.CloudRoute.Crop.P723L459S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,12,1,9,10,2,2,6,1,1,12,1,0,0] [0],.land 723 459 1 0,.corner [1,72057594037927936,6,0,6,2,1,9,10,2,2,5,1,1,1,1,0,0] [0]],[0,1,2,-9,4172402749045849,-7,-13454964334795260]⟩
def localLedger : Ledger := fun key => if key = (723,459,1,0) then some [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-13454964334795260,-8610882487532389),(0,10878787173485113),(0,4172402749045849)] else (none)
end FifthStrict.CloudRoute.Crop.P723L459S1O0
namespace FifthStrict.CloudRoute.Crop.P723L459S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,7,2,12,9,1,10,2,0,4,1,1,6,1,0,0] [0],.corner [2,55137971309978880,5,6,7,1,5,0,0,16919622727949056,4,0,2,1,5,0] [0],.corner [1,72057594037927936,7,0,6,7,2,1,9,10,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,0,6,2,1,10,0] [0],.corner [1,72057594037927936,7,0,6,7,2,12,9,10,2,0,4,1,1,6,1,0,0] [10,0,0]],[0,1,1,2,1,1,3,3,-1,63668139768255964,-6,-679924198342820,-5,-6996342021120067,-7,-12916323731298583,-2,320109258279286922,-5,-7534522176590841,4,-8,5439393586742556,-3,219301370312881648]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P723L459S2O0
namespace FifthStrict.CloudRoute.Crop.P723L616S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(2719696793371278,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 723 616 0 0,.corner [1,72057594037927936,8,0,2,12,1,9,8,5,10,2,1,5,1,1,12,1,0,0] [0]],[0,1,-7,-144941688679470]⟩
def localLedger : Ledger := fun key => if key = (723,616,0,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-144941688679470),(2719696793371278,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P723L616S0O0
namespace FifthStrict.CloudRoute.Crop.P723L616S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 723 616 1 0,.corner [1,72057594037927936,7,0,2,1,9,4,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,1,8,5,10,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,4223971486795033,2,-7,-1380497400977132]⟩
def localLedger : Ledger := fun key => if key = (723,616,1,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1380497400977132),(0,2719696793371278),(0,4223971486795033)] else (none)
end FifthStrict.CloudRoute.Crop.P723L616S1O0
namespace FifthStrict.CloudRoute.Crop.P723L616S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(2719696793371278,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 723 616 2 0,.corner [1,72057594037927936,8,0,2,12,1,9,8,5,10,2,1,5,1,1,12,1,0,0] [0]],[0,1,-7,-763435076737098]⟩
def localLedger : Ledger := fun key => if key = (723,616,2,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-763435076737098),(2719696793371278,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P723L616S2O0
namespace FifthStrict.CloudRoute.Crop.P723L616S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 723 616 3 0,.corner [1,72057594037927936,7,0,6,2,1,9,5,10,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,6,0,2,12,1,5,10,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,3903815273028876,2,-7,-1999386385226028]⟩
def localLedger : Ledger := fun key => if key = (723,616,3,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-1999386385226028),(0,2719696793371278),(0,3903815273028876)] else (none)
end FifthStrict.CloudRoute.Crop.P723L616S3O0
namespace FifthStrict.CloudRoute.Crop.P723L616S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(2719696793371278,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 723 616 4 0,.corner [1,72057594037927936,8,0,2,12,1,9,8,5,10,2,1,5,1,1,12,1,0,0] [0]],[0,1,-7,-41558496785434]⟩
def localLedger : Ledger := fun key => if key = (723,616,4,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-41558496785434),(2719696793371278,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P723L616S4O0
namespace FifthStrict.CloudRoute.Crop.P723L616S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 723 616 5 0,.corner [1,72057594037927936,7,0,2,12,1,8,5,10,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-1380497400977132]⟩
def localLedger : Ledger := fun key => if key = (723,616,5,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1380497400977132),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P723L616S5O0
namespace FifthStrict.CloudRoute.Crop.P723L616S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(2719696793371278,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 723 616 6 0,.corner [1,72057594037927936,8,0,2,12,1,9,8,5,10,2,1,5,1,1,12,1,0,0] [0]],[0,1,-7,-714422942424380]⟩
def localLedger : Ledger := fun key => if key = (723,616,6,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-714422942424380),(2719696793371278,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P723L616S6O0
namespace FifthStrict.CloudRoute.Crop.P723L616S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 723 616 7 0,.corner [1,72057594037927936,6,0,2,12,1,5,10,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-1999386385226028]⟩
def localLedger : Ledger := fun key => if key = (723,616,7,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-1999386385226028),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P723L616S7O0
namespace FifthStrict.CloudRoute.Crop.P723L712S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,12,9,10,0] [0],.land 723 712 1 0],[0,1,-7,-8153045108262023]⟩
def localLedger : Ledger := fun key => if key = (723,712,1,0) then some [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8153045108262023,0),(0,10878787173485113),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P723L712S1O0
namespace FifthStrict.CloudRoute.Crop.P723L712S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,12,9,3,10,2,0,3,1,1,6,1,0,0] [0],.land 723 712 4 0],[0,1,-7,-6297929555514973]⟩
def localLedger : Ledger := fun key => if key = (723,712,4,0) then some [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-6297929555514973,0),(0,10878787173485113),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P723L712S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0723Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P723L275S1O0.localLedger,P723L275S1O0.packet,P723L275S1O0.box),(P723L275S2O0.localLedger,P723L275S2O0.packet,P723L275S2O0.box),(P723L326S0O0.localLedger,P723L326S0O0.packet,P723L326S0O0.box),(P723L459S0O0.localLedger,P723L459S0O0.packet,P723L459S0O0.box),(P723L459S1O0.localLedger,P723L459S1O0.packet,P723L459S1O0.box),(P723L459S2O0.localLedger,P723L459S2O0.packet,P723L459S2O0.box),(P723L616S0O0.localLedger,P723L616S0O0.packet,P723L616S0O0.box),(P723L616S1O0.localLedger,P723L616S1O0.packet,P723L616S1O0.box),(P723L616S2O0.localLedger,P723L616S2O0.packet,P723L616S2O0.box),(P723L616S3O0.localLedger,P723L616S3O0.packet,P723L616S3O0.box),(P723L616S4O0.localLedger,P723L616S4O0.packet,P723L616S4O0.box),(P723L616S5O0.localLedger,P723L616S5O0.packet,P723L616S5O0.box),(P723L616S6O0.localLedger,P723L616S6O0.packet,P723L616S6O0.box),(P723L616S7O0.localLedger,P723L616S7O0.packet,P723L616S7O0.box),(P723L712S1O0.localLedger,P723L712S1O0.packet,P723L712S1O0.box),(P723L712S4O0.localLedger,P723L712S4O0.packet,P723L712S4O0.box)]
private theorem batchOK_Part0723Block0000 : CropRoute.batchPackets batchRows_Part0723Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P723L275S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L275S1O0
namespace FifthStrict.CloudRoute.Crop.P723L275S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L275S2O0
namespace FifthStrict.CloudRoute.Crop.P723L326S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L326S0O0
namespace FifthStrict.CloudRoute.Crop.P723L459S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L459S0O0
namespace FifthStrict.CloudRoute.Crop.P723L459S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L459S1O0
namespace FifthStrict.CloudRoute.Crop.P723L459S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L459S2O0
namespace FifthStrict.CloudRoute.Crop.P723L616S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L616S0O0
namespace FifthStrict.CloudRoute.Crop.P723L616S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L616S1O0
namespace FifthStrict.CloudRoute.Crop.P723L616S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L616S2O0
namespace FifthStrict.CloudRoute.Crop.P723L616S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L616S3O0
namespace FifthStrict.CloudRoute.Crop.P723L616S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L616S4O0
namespace FifthStrict.CloudRoute.Crop.P723L616S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L616S5O0
namespace FifthStrict.CloudRoute.Crop.P723L616S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L616S6O0
namespace FifthStrict.CloudRoute.Crop.P723L616S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L616S7O0
namespace FifthStrict.CloudRoute.Crop.P723L712S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L712S1O0
namespace FifthStrict.CloudRoute.Crop.P723L712S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0723Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0723Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P723L712S4O0
