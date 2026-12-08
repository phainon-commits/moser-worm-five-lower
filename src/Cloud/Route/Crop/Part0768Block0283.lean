import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L35466S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35466 14 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,4,12,1,1,0] [0]],[0,1,-9,-43248967941564]⟩
def localLedger : Ledger := fun key => if key = (768,35466,14,0) then some [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-43248967941564)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35466S14O0
namespace FifthStrict.CloudRoute.Crop.P768L35467S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,10,1,4,0] [0],.land 768 35467 5 0],[0,1,-9,-3862988881398867]⟩
def localLedger : Ledger := fun key => if key = (768,35467,5,0) then some [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3862988881398867,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35467S5O0
namespace FifthStrict.CloudRoute.Crop.P768L35469S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70152857707615368,70742377520284405),(343100530973379353,344869090411386463),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35469 0 0,.corner [1,72057594037927936,5,0,6,2,1,12,0] [0]],[0,1,-9,-640675597806263]⟩
def localLedger : Ledger := fun key => if key = (768,35469,0,0) then some [(70152857707615368,70742377520284405),(343100530973379353,344869090411386463),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-640675597806263)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35469S0O0
namespace FifthStrict.CloudRoute.Crop.P768L35469S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70152857707615368),(343100530973379353,344869090411386463),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35469 1 0,.corner [8,14512603360024064,11,6,2,7,10,1,11,8,5,4,12,0,2,0,6,1,1,2,1,2,2,6,1,1,10,1,0,0,2,3,5,1,1,0,1,0,0,21713604628650240,9,12,0,9,6,2,7,1,8,5,2,3,7,1,1,2,1,0,2,2,5,1,1,0,1,0,0,2173551613535744,11,9,6,2,7,10,1,11,5,4,12,0,2,1,9,1,1,2,1,2,0,2,1,1,2,1,0,2,1,3,1,1,1,1,0,2,0,4,1,1,5,1,0,0,0,7040139082986752,8,5,0,9,6,2,7,10,1,2,0,4,1,1,0,1,0,0,3287305147642880,8,7,1,5,12,0,9,6,2,2,2,6,1,1,12,1,0,0,7088569725706240,10,6,2,7,10,1,11,8,4,12,0,2,1,6,1,1,7,1,2,2,5,1,1,1,1,0,0,2,1,4,1,1,12,1,0,0,10097433471324928,7,0,6,2,7,1,3,4,0,6144387008057088,8,6,2,10,1,11,4,12,0,2,1,5,1,1,10,1,0,0] [1,12,8,0,5,0,4,0,0,0,0]],[0,1,-9,-579399981564230]⟩
def localLedger : Ledger := fun key => if key = (768,35469,1,0) then some [(69563337894946331,70152857707615368),(343100530973379353,344869090411386463),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-579399981564230)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35469S1O0
namespace FifthStrict.CloudRoute.Crop.P768L35471S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35471 15 0,.corner [1,72057594037927936,7,0,6,2,1,11,4,12,1,1,0] [0]],[0,1,-9,-205750371712137]⟩
def localLedger : Ledger := fun key => if key = (768,35471,15,0) then some [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-205750371712137)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35471S15O0
namespace FifthStrict.CloudRoute.Crop.P768L35479S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70152857707615368,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-7265432098855454),(-8159090380113836,-5439393586742557),(-9418152720738551,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,6,2,10,1,3,8,4,2,0,4,1,1,9,1,0,2,0,3,1,1,1,1,0,0] [0],.land 768 35479 0 0],[0,1,-6,-7622740847819595]⟩
def localLedger : Ledger := fun key => if key = (768,35479,0,0) then some [(70152857707615368,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-7265432098855454),(-7622740847819595,-5439393586742557),(-9418152720738551,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35479S0O0
namespace FifthStrict.CloudRoute.Crop.P768L35522S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35522 6 0,.corner [1,72057594037927936,6,0,6,2,7,1,12,0] [0]],[0,1,-9,-807807422569714]⟩
def localLedger : Ledger := fun key => if key = (768,35522,6,0) then some [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-2152720621883098,-807807422569714)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35522S6O0
namespace FifthStrict.CloudRoute.Crop.P768L35527S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35527 0 0,.corner [1,72057594037927936,6,0,6,2,7,1,12,1,3,0] [0]],[0,1,-9,-825839835477705]⟩
def localLedger : Ledger := fun key => if key = (768,35527,0,0) then some [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-825839835477705)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35527S0O0
namespace FifthStrict.CloudRoute.Crop.P768L35527S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35527 4 0,.corner [1,72057594037927936,7,0,9,6,2,7,1,12,2,2,5,1,1,2,1,0,0] [0]],[0,1,-9,-120788703733897]⟩
def localLedger : Ledger := fun key => if key = (768,35527,4,0) then some [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-120788703733897)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35527S4O0
namespace FifthStrict.CloudRoute.Crop.P768L35527S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35527 8 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,1,0] [0]],[0,1,-9,-37843207236838]⟩
def localLedger : Ledger := fun key => if key = (768,35527,8,0) then some [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-37843207236838)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35527S8O0
namespace FifthStrict.CloudRoute.Crop.P768L35527S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35527 11 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,1,0] [0]],[0,1,-9,-35576275328405]⟩
def localLedger : Ledger := fun key => if key = (768,35527,11,0) then some [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-35576275328405)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35527S11O0
namespace FifthStrict.CloudRoute.Crop.P768L35527S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35527 14 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,4,12,2,0,4,1,1,6,1,0,0] [0]],[0,1,-9,-203532438967650]⟩
def localLedger : Ledger := fun key => if key = (768,35527,14,0) then some [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-203532438967650)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35527S14O0
namespace FifthStrict.CloudRoute.Crop.P768L35528S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71331897332953441,71921417145622478),(344426950551884685,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-9956332876209325,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35528 0 0,.corner [1,72057594037927936,7,0,9,6,2,7,1,12,2,2,5,1,1,2,1,0,0] [0]],[0,1,-9,-978218588437831]⟩
def localLedger : Ledger := fun key => if key = (768,35528,0,0) then some [(71331897332953441,71921417145622478),(344426950551884685,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-9956332876209325,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-978218588437831)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35528S0O0
namespace FifthStrict.CloudRoute.Crop.P768L35528S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71331897332953441,71921417145622478),(344426950551884685,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9956332876209325,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35528 1 0,.corner [1,72057594037927936,7,0,9,6,2,7,1,12,2,2,5,1,1,2,1,0,0] [0]],[0,1,-9,-980061821693321]⟩
def localLedger : Ledger := fun key => if key = (768,35528,1,0) then some [(71331897332953441,71921417145622478),(344426950551884685,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9956332876209325,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-980061821693321)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35528S1O0
namespace FifthStrict.CloudRoute.Crop.P768L35528S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35528 2 0,.corner [1,72057594037927936,7,0,9,6,2,7,1,12,2,2,5,1,1,2,1,0,0] [0]],[0,1,-9,-294509474896176]⟩
def localLedger : Ledger := fun key => if key = (768,35528,2,0) then some [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-294509474896176)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35528S2O0
namespace FifthStrict.CloudRoute.Crop.P768L35528S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35528 7 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,1,0] [0]],[0,1,-9,-213670942448786]⟩
def localLedger : Ledger := fun key => if key = (768,35528,7,0) then some [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-213670942448786)] else (none)
end FifthStrict.CloudRoute.Crop.P768L35528S7O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0283 : List (Ledger × CropRoute.Packet × Box) := [(P768L35466S14O0.localLedger,P768L35466S14O0.packet,P768L35466S14O0.box),(P768L35467S5O0.localLedger,P768L35467S5O0.packet,P768L35467S5O0.box),(P768L35469S0O0.localLedger,P768L35469S0O0.packet,P768L35469S0O0.box),(P768L35469S1O0.localLedger,P768L35469S1O0.packet,P768L35469S1O0.box),(P768L35471S15O0.localLedger,P768L35471S15O0.packet,P768L35471S15O0.box),(P768L35479S0O0.localLedger,P768L35479S0O0.packet,P768L35479S0O0.box),(P768L35522S6O0.localLedger,P768L35522S6O0.packet,P768L35522S6O0.box),(P768L35527S0O0.localLedger,P768L35527S0O0.packet,P768L35527S0O0.box),(P768L35527S4O0.localLedger,P768L35527S4O0.packet,P768L35527S4O0.box),(P768L35527S8O0.localLedger,P768L35527S8O0.packet,P768L35527S8O0.box),(P768L35527S11O0.localLedger,P768L35527S11O0.packet,P768L35527S11O0.box),(P768L35527S14O0.localLedger,P768L35527S14O0.packet,P768L35527S14O0.box),(P768L35528S0O0.localLedger,P768L35528S0O0.packet,P768L35528S0O0.box),(P768L35528S1O0.localLedger,P768L35528S1O0.packet,P768L35528S1O0.box),(P768L35528S2O0.localLedger,P768L35528S2O0.packet,P768L35528S2O0.box),(P768L35528S7O0.localLedger,P768L35528S7O0.packet,P768L35528S7O0.box)]
private theorem batchOK_Part0768Block0283 : CropRoute.batchPackets batchRows_Part0768Block0283 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L35466S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35466S14O0
namespace FifthStrict.CloudRoute.Crop.P768L35467S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35467S5O0
namespace FifthStrict.CloudRoute.Crop.P768L35469S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35469S0O0
namespace FifthStrict.CloudRoute.Crop.P768L35469S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35469S1O0
namespace FifthStrict.CloudRoute.Crop.P768L35471S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35471S15O0
namespace FifthStrict.CloudRoute.Crop.P768L35479S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35479S0O0
namespace FifthStrict.CloudRoute.Crop.P768L35522S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35522S6O0
namespace FifthStrict.CloudRoute.Crop.P768L35527S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35527S0O0
namespace FifthStrict.CloudRoute.Crop.P768L35527S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35527S4O0
namespace FifthStrict.CloudRoute.Crop.P768L35527S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35527S8O0
namespace FifthStrict.CloudRoute.Crop.P768L35527S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35527S11O0
namespace FifthStrict.CloudRoute.Crop.P768L35527S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35527S14O0
namespace FifthStrict.CloudRoute.Crop.P768L35528S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35528S0O0
namespace FifthStrict.CloudRoute.Crop.P768L35528S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35528S1O0
namespace FifthStrict.CloudRoute.Crop.P768L35528S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35528S2O0
namespace FifthStrict.CloudRoute.Crop.P768L35528S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0283 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0283 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L35528S7O0
