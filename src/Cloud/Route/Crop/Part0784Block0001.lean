import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P784L413S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,10,1,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,6,2,7,10,1,12,2,0,3,1,1,6,1,0,0] [0],.land 784 413 15 0],[0,1,2,-7,-15834703127270789,0,-6,-1324346520823077,-5,-15064321698468434]⟩
def localLedger : Ledger := fun key => if key = (784,413,15,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-15064321698468434,-12916323731298583),(-5439393586742557,-1324346520823077),(-15834703127270789,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L413S15O0
namespace FifthStrict.CloudRoute.Crop.P784L413S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,10,1,12,2,0,3,1,1,6,1,0,0] [0],.land 784 413 16 0],[0,1,-7,-16742638900211846]⟩
def localLedger : Ledger := fun key => if key = (784,413,16,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-16742638900211846,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L413S16O0
namespace FifthStrict.CloudRoute.Crop.P784L422S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,10,1,4,12,1,1,0] [0],.land 784 422 0 0],[0,1,-7,-12479453670741374]⟩
def localLedger : Ledger := fun key => if key = (784,422,0,0) then some [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12479453670741374,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L422S0O0
namespace FifthStrict.CloudRoute.Crop.P784L428S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,5,0] [0],.corner [1,72057594037927936,5,0,2,10,1,4,0] [0],.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.corner [1,72057594037927936,7,0,6,2,10,1,8,4,1,3,0] [0]],[0,1,2,-7,-6458161865649292,-3,3537118876014220,2,3,2,-7,-6458161865649292,-3,3537118876014220,-2,343100530973379353]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P784L428S0O0
namespace FifthStrict.CloudRoute.Crop.P784L428S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,5,0] [0],.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.corner [3,44910269323327488,6,0,2,10,1,8,5,0,13085269534860544,4,0,2,1,4,0,14062055179739904,5,0,2,10,1,5,0] [6,10,0,0,0]],[0,1,2,-3,3537118876014220,-2,343100530973379353]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P784L428S1O0
namespace FifthStrict.CloudRoute.Crop.P784L428S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.land 784 428 2 0],[0,1,0,-7,-4945069124155146,-5,-10720624357451564]⟩
def localLedger : Ledger := fun key => if key = (784,428,2,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10720624357451564,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4945069124155146),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L428S2O0
namespace FifthStrict.CloudRoute.Crop.P784L428S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,0,2,10,1,4,0] [0]],[0,1,0,2,-5,-9687242798473938,-1,57772941641565597,-3,3537118876014220,2,-2,350174768725407793]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P784L428S3O0
namespace FifthStrict.CloudRoute.Crop.P784L428S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.corner [1,72057594037927936,7,0,6,2,10,1,8,5,1,3,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [6,2,0,10,0,9,12,0,0,0,0],.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [6,12,0,2,0,0,0],.land 784 428 4 0],[0,1,2,3,-1,57772941641565597,-6,-8159090380113836,-3,3537118876014220,4,-2,350174768725407793,5,0,-7,-6759949157543298,-5,-9124627912864902]⟩
def localLedger : Ledger := fun key => if key = (784,428,4,0) then some [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9124627912864902,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-6759949157543298),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L428S4O0
namespace FifthStrict.CloudRoute.Crop.P784L428S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 784 428 5 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-7,-4656508724222740]⟩
def localLedger : Ledger := fun key => if key = (784,428,5,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4656508724222740),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L428S5O0
namespace FifthStrict.CloudRoute.Crop.P784L428S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 784 428 6 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,1,5,0] [0]],[0,1,-7,-4330308319468683]⟩
def localLedger : Ledger := fun key => if key = (784,428,6,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4330308319468683),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L428S6O0
namespace FifthStrict.CloudRoute.Crop.P784L428S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,10,1,8,5,1,3,0] [0],.land 784 428 7 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,2,-7,-5641792559755990,-5,-9996993175085076]⟩
def localLedger : Ledger := fun key => if key = (784,428,7,0) then some [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9996993175085076,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5641792559755990),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L428S7O0
namespace FifthStrict.CloudRoute.Crop.P784L428S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 784 428 8 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,5,1,5,0] [0]],[0,1,-7,-4468388684043862]⟩
def localLedger : Ledger := fun key => if key = (784,428,8,0) then some [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4468388684043862),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L428S8O0
namespace FifthStrict.CloudRoute.Crop.P784L428S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 784 428 9 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-7,-4581816704546786]⟩
def localLedger : Ledger := fun key => if key = (784,428,9,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4581816704546786),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L428S9O0
namespace FifthStrict.CloudRoute.Crop.P784L428S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,0,2,10,1,8,4,0] [0],.corner [1,72057594037927936,7,0,2,10,1,8,5,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,10,1,8,4,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,10,1,8,4,0] [0],.corner [1,72057594037927936,8,0,2,7,10,1,8,5,4,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,10,1,8,5,12,1,1,0] [0],.land 784 428 11 0],[0,1,1,2,0,-7,-7534522176590841,0,-8,1359848396685639,3,-6,-4079545190056918,4,0,-7,-7534522176590841,0,-8,1359848396685639,5,0,-7,-7534522176590841,0,-8,1359848396685639,-6,-4079545190056918,-4,-4079545190056918,2,-2,348406209287400683,-1,58362461454234633,0,-7,-6458161865649292,-1,57772941641565597,1,6,0,-7,-6458161865649292,-1,57772941641565597,-6,-2719696793371279,-3,3537118876014220,7,1,2,0,-7,-6458161865649292,-1,57772941641565597,3,-6,-2719696793371279,-3,3537118876014220,-2,350174768725407793,8,0,-7,-6823926933561753,5,-6,-649045087353768,-5,-8993416798729358]⟩
def localLedger : Ledger := fun key => if key = (784,428,11,0) then some [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8993416798729358,-8610882487532389),(-5439393586742557,-649045087353768),(-8610882487532389,-6823926933561753),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L428S11O0
namespace FifthStrict.CloudRoute.Crop.P784L428S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.land 784 428 12 0],[0,1,0,-7,-5410200173094030,-5,-10057644051986800]⟩
def localLedger : Ledger := fun key => if key = (784,428,12,0) then some [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10057644051986800,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-5410200173094030),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P784L428S12O0
namespace FifthStrict.CloudRoute.Crop.P784L874S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,8,4,5,2,0,3,1,1,2,1,0,0] [0],.land 784 874 5 0],[0,1,-5,-4180659828746655]⟩
def localLedger : Ledger := fun key => if key = (784,874,5,0) then some [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4180659828746655,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P784L874S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0784Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P784L413S15O0.localLedger,P784L413S15O0.packet,P784L413S15O0.box),(P784L413S16O0.localLedger,P784L413S16O0.packet,P784L413S16O0.box),(P784L422S0O0.localLedger,P784L422S0O0.packet,P784L422S0O0.box),(P784L428S0O0.localLedger,P784L428S0O0.packet,P784L428S0O0.box),(P784L428S1O0.localLedger,P784L428S1O0.packet,P784L428S1O0.box),(P784L428S2O0.localLedger,P784L428S2O0.packet,P784L428S2O0.box),(P784L428S3O0.localLedger,P784L428S3O0.packet,P784L428S3O0.box),(P784L428S4O0.localLedger,P784L428S4O0.packet,P784L428S4O0.box),(P784L428S5O0.localLedger,P784L428S5O0.packet,P784L428S5O0.box),(P784L428S6O0.localLedger,P784L428S6O0.packet,P784L428S6O0.box),(P784L428S7O0.localLedger,P784L428S7O0.packet,P784L428S7O0.box),(P784L428S8O0.localLedger,P784L428S8O0.packet,P784L428S8O0.box),(P784L428S9O0.localLedger,P784L428S9O0.packet,P784L428S9O0.box),(P784L428S11O0.localLedger,P784L428S11O0.packet,P784L428S11O0.box),(P784L428S12O0.localLedger,P784L428S12O0.packet,P784L428S12O0.box),(P784L874S5O0.localLedger,P784L874S5O0.packet,P784L874S5O0.box)]
private theorem batchOK_Part0784Block0001 : CropRoute.batchPackets batchRows_Part0784Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P784L413S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L413S15O0
namespace FifthStrict.CloudRoute.Crop.P784L413S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L413S16O0
namespace FifthStrict.CloudRoute.Crop.P784L422S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L422S0O0
namespace FifthStrict.CloudRoute.Crop.P784L428S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L428S0O0
namespace FifthStrict.CloudRoute.Crop.P784L428S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L428S1O0
namespace FifthStrict.CloudRoute.Crop.P784L428S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L428S2O0
namespace FifthStrict.CloudRoute.Crop.P784L428S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L428S3O0
namespace FifthStrict.CloudRoute.Crop.P784L428S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L428S4O0
namespace FifthStrict.CloudRoute.Crop.P784L428S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L428S5O0
namespace FifthStrict.CloudRoute.Crop.P784L428S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L428S6O0
namespace FifthStrict.CloudRoute.Crop.P784L428S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L428S7O0
namespace FifthStrict.CloudRoute.Crop.P784L428S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L428S8O0
namespace FifthStrict.CloudRoute.Crop.P784L428S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L428S9O0
namespace FifthStrict.CloudRoute.Crop.P784L428S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L428S11O0
namespace FifthStrict.CloudRoute.Crop.P784L428S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L428S12O0
namespace FifthStrict.CloudRoute.Crop.P784L874S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0784Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0784Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P784L874S5O0
