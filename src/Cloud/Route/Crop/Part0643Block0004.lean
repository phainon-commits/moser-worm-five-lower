import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P643L3227S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(332489174345336692,336026293221350912),(223722768907899423,224607048626902978),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,12,1,5,10,4,2,0,4,1,1,6,1,0,0] [0],.land 643 3227 0 0],[0,1,-5,-6364298923079546]⟩
def localLedger : Ledger := fun key => if key = (643,3227,0,0) then some [(70742377520284405,71921417145622478),(332489174345336692,336026293221350912),(223722768907899423,224607048626902978),(-16318180760227671,-13598483966856393),(-6364298923079546,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3227S0O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,1,9,3,10,1,2,0] [0],.land 643 3321 0 0],[0,1,-7,-12909686506311749]⟩
def localLedger : Ledger := fun key => if key = (643,3321,0,0) then some [(66026219018932111,75458536021636699),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-12909686506311749,-8610882487532389),(-2719696793371279,0),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3321S0O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,1,9,10,11,2,1,5,1,1,7,1,0,0] [0],.land 643 3321 1 0],[0,1,-7,-14674964974267954]⟩
def localLedger : Ledger := fun key => if key = (643,3321,1,0) then some [(66026219018932111,75458536021636699),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-14674964974267954,-8610882487532389),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3321S1O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3321 2 0,.corner [1,72057594037927936,5,4,0,2,1,5,0] [0]],[0,1,-7,-3676773323430411]⟩
def localLedger : Ledger := fun key => if key = (643,3321,2,0) then some [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-3676773323430411),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3321S2O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3321 3 0,.corner [1,72057594037927936,8,0,6,2,1,9,5,10,11,2,2,4,1,1,1,1,0,2,0,3,1,1,5,1,0,0] [0]],[0,1,-7,-2835441825810491]⟩
def localLedger : Ledger := fun key => if key = (643,3321,3,0) then some [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-2835441825810491),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3321S3O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3321 4 0,.corner [1,72057594037927936,5,0,6,2,1,5,0] [0]],[0,1,-7,-84302340992793]⟩
def localLedger : Ledger := fun key => if key = (643,3321,4,0) then some [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-84302340992793),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3321S4O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3321 6 0,.corner [1,72057594037927936,6,0,6,2,1,9,5,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,-84302340992793]⟩
def localLedger : Ledger := fun key => if key = (643,3321,6,0) then some [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-84302340992793),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3321S6O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,6,2,1,9,10,5,0,2,0,4,1,1,2,1,0,0] [0],.land 643 3321 7 0,.corner [1,72057594037927936,6,0,6,2,1,9,5,2,2,5,1,1,1,1,0,0] [0]],[0,1,2,-7,-100630591801787,-6,-21633491890612855]⟩
def localLedger : Ledger := fun key => if key = (643,3321,7,0) then some [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-21633491890612855,-10878787173485114),(-8610882487532389,-100630591801787),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3321S7O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3321 8 0,.corner [1,72057594037927936,6,0,2,1,5,10,11,1,1,0] [0]],[0,1,-7,-4266982664676271]⟩
def localLedger : Ledger := fun key => if key = (643,3321,8,0) then some [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-4266982664676271),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3321S8O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3321 9 0,.corner [1,72057594037927936,6,0,2,1,5,10,11,1,1,0] [0]],[0,1,-7,-4266982664676271]⟩
def localLedger : Ledger := fun key => if key = (643,3321,9,0) then some [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-4266982664676271),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3321S9O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3321 10 0,.corner [1,72057594037927936,7,0,2,1,8,5,10,11,1,1,0] [0]],[0,1,-7,-1515838856402930]⟩
def localLedger : Ledger := fun key => if key = (643,3321,10,0) then some [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1515838856402930),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3321S10O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3321 11 0,.corner [1,72057594037927936,7,0,2,1,8,5,10,11,1,1,0] [0]],[0,1,-7,-1515838856402930]⟩
def localLedger : Ledger := fun key => if key = (643,3321,11,0) then some [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1515838856402930),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3321S11O0
namespace FifthStrict.CloudRoute.Crop.P643L3487S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(218417090593878093,219301370312881648),(-21757574346970227,-20397725950284588),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3487 0 0,.corner [1,72057594037927936,9,11,0,6,2,12,1,8,5,4,2,0,4,1,1,0,1,0,2,0,3,1,1,1,1,0,0] [0]],[0,1,-7,-481764103370659]⟩
def localLedger : Ledger := fun key => if key = (643,3487,0,0) then some [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(218417090593878093,219301370312881648),(-21757574346970227,-20397725950284588),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-2152720621883098,-481764103370659),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3487S0O0
namespace FifthStrict.CloudRoute.Crop.P643L3526S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(218417090593878093,219301370312881648),(-16318180760227671,-14958332363542032),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3526 0 0,.corner [1,72057594037927936,6,11,6,2,1,5,10,2,0,3,1,1,6,1,0,0] [0]],[0,1,-7,-1134354424351094]⟩
def localLedger : Ledger := fun key => if key = (643,3526,0,0) then some [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(218417090593878093,219301370312881648),(-16318180760227671,-14958332363542032),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-1134354424351094),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3526S0O0
namespace FifthStrict.CloudRoute.Crop.P643L3601S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(218417090593878093,219301370312881648),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-19037877553598949,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3601 0 0,.corner [1,72057594037927936,7,0,6,2,12,1,5,11,2,0,3,1,1,6,1,0,0] [0]],[0,1,-7,-581608546821493]⟩
def localLedger : Ledger := fun key => if key = (643,3601,0,0) then some [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(218417090593878093,219301370312881648),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-19037877553598949,-16318180760227671),(-4305441243766195,-581608546821493),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3601S0O0
namespace FifthStrict.CloudRoute.Crop.P643L3601S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(218417090593878093,219301370312881648),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,12,1,5,11,2,0,3,1,1,6,1,0,0] [0],.land 643 3601 1 0,.corner [1,72057594037927936,7,0,6,2,1,10,5,11,2,0,3,1,1,6,1,0,0] [0]],[0,1,2,-9,4279727491333760,0,-7,-1385092513748931,-5,-1852614433657995]⟩
def localLedger : Ledger := fun key => if key = (643,3601,1,0) then some [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(218417090593878093,219301370312881648),(-16318180760227671,-13598483966856393),(-1852614433657995,0),(-21757574346970227,-19037877553598949),(-4305441243766195,-1385092513748931),(-5439393586742557,-2719696793371279),(2152720621883097,4279727491333760)] else (none)
end FifthStrict.CloudRoute.Crop.P643L3601S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0643Block0004 : List (Ledger × CropRoute.Packet × Box) := [(P643L3227S0O0.localLedger,P643L3227S0O0.packet,P643L3227S0O0.box),(P643L3321S0O0.localLedger,P643L3321S0O0.packet,P643L3321S0O0.box),(P643L3321S1O0.localLedger,P643L3321S1O0.packet,P643L3321S1O0.box),(P643L3321S2O0.localLedger,P643L3321S2O0.packet,P643L3321S2O0.box),(P643L3321S3O0.localLedger,P643L3321S3O0.packet,P643L3321S3O0.box),(P643L3321S4O0.localLedger,P643L3321S4O0.packet,P643L3321S4O0.box),(P643L3321S6O0.localLedger,P643L3321S6O0.packet,P643L3321S6O0.box),(P643L3321S7O0.localLedger,P643L3321S7O0.packet,P643L3321S7O0.box),(P643L3321S8O0.localLedger,P643L3321S8O0.packet,P643L3321S8O0.box),(P643L3321S9O0.localLedger,P643L3321S9O0.packet,P643L3321S9O0.box),(P643L3321S10O0.localLedger,P643L3321S10O0.packet,P643L3321S10O0.box),(P643L3321S11O0.localLedger,P643L3321S11O0.packet,P643L3321S11O0.box),(P643L3487S0O0.localLedger,P643L3487S0O0.packet,P643L3487S0O0.box),(P643L3526S0O0.localLedger,P643L3526S0O0.packet,P643L3526S0O0.box),(P643L3601S0O0.localLedger,P643L3601S0O0.packet,P643L3601S0O0.box),(P643L3601S1O0.localLedger,P643L3601S1O0.packet,P643L3601S1O0.box)]
private theorem batchOK_Part0643Block0004 : CropRoute.batchPackets batchRows_Part0643Block0004 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P643L3227S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3227S0O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3321S0O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3321S1O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3321S2O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3321S3O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3321S4O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3321S6O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3321S7O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3321S8O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3321S9O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3321S10O0
namespace FifthStrict.CloudRoute.Crop.P643L3321S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3321S11O0
namespace FifthStrict.CloudRoute.Crop.P643L3487S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3487S0O0
namespace FifthStrict.CloudRoute.Crop.P643L3526S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3526S0O0
namespace FifthStrict.CloudRoute.Crop.P643L3601S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3601S0O0
namespace FifthStrict.CloudRoute.Crop.P643L3601S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0643Block0004 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0643Block0004 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P643L3601S1O0
