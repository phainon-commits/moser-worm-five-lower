import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P513L4211S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,7,1,3,4,1,4,0] [0],.land 513 4211 0 0],[0,1,-7,-3403193697298491]⟩
def localLedger : Ledger := fun key => if key = (513,4211,0,0) then some [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-3403193697298491,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4211S0O0
namespace FifthStrict.CloudRoute.Crop.P513L4211S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,2,7,1,4,1,4,0] [0],.land 513 4211 1 0],[0,1,-7,-3890664041541014]⟩
def localLedger : Ledger := fun key => if key = (513,4211,1,0) then some [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-3890664041541014,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4211S1O0
namespace FifthStrict.CloudRoute.Crop.P513L4211S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 4211 3 0,.corner [1,72057594037927936,7,0,9,2,10,1,5,12,2,2,5,1,1,10,1,0,0] [0]],[0,1,-7,-76361594129813]⟩
def localLedger : Ledger := fun key => if key = (513,4211,3,0) then some [(56593902016227524,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-76361594129813),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4211S3O0
namespace FifthStrict.CloudRoute.Crop.P513L4212S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 4212 3 0,.corner [1,72057594037927936,7,0,9,2,10,1,5,12,2,2,5,1,1,10,1,0,0] [0]],[0,1,-7,-284256399840520]⟩
def localLedger : Ledger := fun key => if key = (513,4212,3,0) then some [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-284256399840520),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4212S3O0
namespace FifthStrict.CloudRoute.Crop.P513L4212S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 4212 6 0,.corner [1,72057594037927936,9,0,9,2,10,1,8,5,4,12,2,2,6,1,1,10,1,0,2,2,5,1,1,0,1,0,0] [0]],[0,1,-7,-145028878368256]⟩
def localLedger : Ledger := fun key => if key = (513,4212,6,0) then some [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-145028878368256),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4212S6O0
namespace FifthStrict.CloudRoute.Crop.P513L4212S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 4212 14 0,.corner [1,72057594037927936,9,0,9,2,10,1,8,5,4,12,2,3,8,1,1,1,1,2,2,5,1,1,5,1,0,0,0] [0]],[0,1,-7,-317400731370145]⟩
def localLedger : Ledger := fun key => if key = (513,4212,14,0) then some [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-317400731370145),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4212S14O0
namespace FifthStrict.CloudRoute.Crop.P513L4213S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,2,7,1,4,1,4,0] [0],.land 513 4213 0 0],[0,1,-7,-3988898718341041]⟩
def localLedger : Ledger := fun key => if key = (513,4213,0,0) then some [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-3988898718341041,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4213S0O0
namespace FifthStrict.CloudRoute.Crop.P513L4213S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,6,2,7,10,1,4,12,2,2,6,1,1,2,1,0,2,2,5,1,1,0,1,0,0] [0],.land 513 4213 1 0],[0,1,-7,-3988900880068862]⟩
def localLedger : Ledger := fun key => if key = (513,4213,1,0) then some [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-3988900880068862,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4213S1O0
namespace FifthStrict.CloudRoute.Crop.P513L4213S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,4,12,2,2,5,1,1,7,1,0,0] [0],.land 513 4213 9 0],[0,1,-7,-3846788172531320]⟩
def localLedger : Ledger := fun key => if key = (513,4213,9,0) then some [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-3846788172531320,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4213S9O0
namespace FifthStrict.CloudRoute.Crop.P513L4213S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,7,1,4,12,2,2,6,1,1,2,1,0,0] [0],.land 513 4213 10 0],[0,1,-7,-4049817649492586]⟩
def localLedger : Ledger := fun key => if key = (513,4213,10,0) then some [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4049817649492586,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4213S10O0
namespace FifthStrict.CloudRoute.Crop.P513L4214S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 4214 3 0,.corner [1,72057594037927936,7,0,9,2,10,1,5,12,2,2,5,1,1,10,1,0,0] [0]],[0,1,-7,-100835235368855]⟩
def localLedger : Ledger := fun key => if key = (513,4214,3,0) then some [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-100835235368855),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4214S3O0
namespace FifthStrict.CloudRoute.Crop.P513L4214S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 4214 7 0,.corner [1,72057594037927936,8,0,9,2,10,1,5,4,12,2,2,6,1,1,10,1,0,0] [0]],[0,1,-7,-707591882509585]⟩
def localLedger : Ledger := fun key => if key = (513,4214,7,0) then some [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-707591882509585),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4214S7O0
namespace FifthStrict.CloudRoute.Crop.P513L4214S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 4214 16 0,.corner [1,72057594037927936,9,0,9,2,10,1,8,5,4,12,2,3,8,1,1,1,1,2,2,5,1,1,5,1,0,0,0] [0]],[0,1,-7,-213595281975047]⟩
def localLedger : Ledger := fun key => if key = (513,4214,16,0) then some [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-213595281975047),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4214S16O0
namespace FifthStrict.CloudRoute.Crop.P513L4259S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 4259 2 0,.corner [1,72057594037927936,7,0,2,10,1,8,5,12,1,4,0] [0]],[0,1,-7,-769072862894625]⟩
def localLedger : Ledger := fun key => if key = (513,4259,2,0) then some [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-769072862894625),(-4079545190056918,-2719696793371279),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4259S2O0
namespace FifthStrict.CloudRoute.Crop.P513L4320S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2152720621883098,-2018175583015405),(-7479166181771017,-6799241983428197),(-3229080932824647,-2152720621883098),(-3059658892542689,-2719696793371279),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 4320 1 0,.corner [1,72057594037927936,9,0,9,2,10,1,8,5,4,12,1,5,0] [0]],[0,1,-7,-2241407667473098]⟩
def localLedger : Ledger := fun key => if key = (513,4320,1,0) then some [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2152720621883098,-2018175583015405),(-7479166181771017,-6799241983428197),(-3229080932824647,-2241407667473098),(-3059658892542689,-2719696793371279),(-538180155470775,0)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4320S1O0
namespace FifthStrict.CloudRoute.Crop.P513L4350S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,1,5,0] [0],.land 513 4350 3 0],[0,1,0,-7,-3260442559477773,-5,-3535839478131330]⟩
def localLedger : Ledger := fun key => if key = (513,4350,3,0) then some [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-3535839478131330,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3260442559477773),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P513L4350S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0513Block0010 : List (Ledger × CropRoute.Packet × Box) := [(P513L4211S0O0.localLedger,P513L4211S0O0.packet,P513L4211S0O0.box),(P513L4211S1O0.localLedger,P513L4211S1O0.packet,P513L4211S1O0.box),(P513L4211S3O0.localLedger,P513L4211S3O0.packet,P513L4211S3O0.box),(P513L4212S3O0.localLedger,P513L4212S3O0.packet,P513L4212S3O0.box),(P513L4212S6O0.localLedger,P513L4212S6O0.packet,P513L4212S6O0.box),(P513L4212S14O0.localLedger,P513L4212S14O0.packet,P513L4212S14O0.box),(P513L4213S0O0.localLedger,P513L4213S0O0.packet,P513L4213S0O0.box),(P513L4213S1O0.localLedger,P513L4213S1O0.packet,P513L4213S1O0.box),(P513L4213S9O0.localLedger,P513L4213S9O0.packet,P513L4213S9O0.box),(P513L4213S10O0.localLedger,P513L4213S10O0.packet,P513L4213S10O0.box),(P513L4214S3O0.localLedger,P513L4214S3O0.packet,P513L4214S3O0.box),(P513L4214S7O0.localLedger,P513L4214S7O0.packet,P513L4214S7O0.box),(P513L4214S16O0.localLedger,P513L4214S16O0.packet,P513L4214S16O0.box),(P513L4259S2O0.localLedger,P513L4259S2O0.packet,P513L4259S2O0.box),(P513L4320S1O0.localLedger,P513L4320S1O0.packet,P513L4320S1O0.box),(P513L4350S3O0.localLedger,P513L4350S3O0.packet,P513L4350S3O0.box)]
private theorem batchOK_Part0513Block0010 : CropRoute.batchPackets batchRows_Part0513Block0010 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P513L4211S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4211S0O0
namespace FifthStrict.CloudRoute.Crop.P513L4211S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4211S1O0
namespace FifthStrict.CloudRoute.Crop.P513L4211S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4211S3O0
namespace FifthStrict.CloudRoute.Crop.P513L4212S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4212S3O0
namespace FifthStrict.CloudRoute.Crop.P513L4212S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4212S6O0
namespace FifthStrict.CloudRoute.Crop.P513L4212S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4212S14O0
namespace FifthStrict.CloudRoute.Crop.P513L4213S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4213S0O0
namespace FifthStrict.CloudRoute.Crop.P513L4213S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4213S1O0
namespace FifthStrict.CloudRoute.Crop.P513L4213S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4213S9O0
namespace FifthStrict.CloudRoute.Crop.P513L4213S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4213S10O0
namespace FifthStrict.CloudRoute.Crop.P513L4214S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4214S3O0
namespace FifthStrict.CloudRoute.Crop.P513L4214S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4214S7O0
namespace FifthStrict.CloudRoute.Crop.P513L4214S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4214S16O0
namespace FifthStrict.CloudRoute.Crop.P513L4259S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4259S2O0
namespace FifthStrict.CloudRoute.Crop.P513L4320S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4320S1O0
namespace FifthStrict.CloudRoute.Crop.P513L4350S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0513Block0010 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0513Block0010 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L4350S3O0
