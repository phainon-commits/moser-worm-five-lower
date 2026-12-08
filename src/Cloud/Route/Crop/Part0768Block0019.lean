import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L14838S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-11301783264886261,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,5,6,2,7,1,12,0,2,0,3,1,1,6,1,0,0] [6,0,12,0,10,5,0,0,0],.corner [1,72057594037927936,6,5,6,2,1,12,0,2,0,3,1,1,6,1,0,0] [12,0,10,5,0,6,0,0,0]],[0,1,-2,371397481981493114]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L14838S4O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,2,7,1,0] [0],.land 768 14838 5 0],[0,1,-7,-16888802685686201]⟩
def localLedger : Ledger := fun key => if key = (768,14838,5,0) then some [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16888802685686201,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L14838S5O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,4,0,9,2,6,7,1,12,2,3,7,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,0,2,7,1,12,0] [0],.land 768 14838 6 0,.corner [1,72057594037927936,7,0,9,2,7,1,11,12,2,2,5,1,1,7,1,0,0] [0]],[0,1,2,3,-9,-12718165347694,-7,-15375526197327259,-4,-21011444622017277]⟩
def localLedger : Ledger := fun key => if key = (768,14838,6,0) then some [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21011444622017277,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15375526197327259,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-12718165347694)] else (none)
end FifthStrict.CloudRoute.Crop.P768L14838S6O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,6,7,1,0] [0],.land 768 14838 8 0],[0,1,-7,-16649311345565803]⟩
def localLedger : Ledger := fun key => if key = (768,14838,8,0) then some [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16649311345565803,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L14838S8O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,5,6,2,1,12,0,1,3,0] [0],.corner [1,72057594037927936,6,5,6,2,1,12,0,1,1,0] [0],.corner [1,72057594037927936,7,5,6,2,7,1,12,0,0] [0],.land 768 14838 9 0,.corner [1,72057594037927936,8,5,6,2,7,1,11,12,0,2,0,4,1,1,6,1,0,0] [0]],[0,1,2,3,4,-9,-73691139694767,-7,-17163558291752820,-6,-21345639816829843,-5,-12646485335449112]⟩
def localLedger : Ledger := fun key => if key = (768,14838,9,0) then some [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12646485335449112,-10763603109415486),(-21345639816829843,-16318180760227671),(-17163558291752820,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-73691139694767)] else (none)
end FifthStrict.CloudRoute.Crop.P768L14838S9O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,20923340974845184,6,2,1,12,0,5,6,0,40684005048823552,4,0,2,1,4,0,10450248014259200,5,6,2,1,12,0,0] [5,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L14838S10O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,5,6,2,1,12,0,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,5,2,1,11,12,0,1,1,0] [0],.corner [1,72057594037927936,7,5,6,2,1,11,12,0,1,1,0] [0],.corner [1,72057594037927936,8,5,6,2,7,1,11,12,0,0] [0],.corner [1,72057594037927936,8,5,6,2,1,11,8,12,0,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,5,2,1,12,0,0] [0],.corner [1,72057594037927936,7,5,6,2,1,11,12,0,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,5,6,2,1,11,12,0,2,0,3,1,1,6,1,0,0] [10,5,0,6,0,0,0],.corner [1,72057594037927936,8,5,6,2,1,11,8,12,0,2,0,4,1,1,6,1,0,0] [0]],[0,1,2,3,4,5,-7,-15069044353181680,4,5,-7,-15069044353181680,-5,-11301783264886261,-6,-19037877553598949,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,0,1,6,7,8,4,9,-7,-15069044353181680,-5,-11301783264886261,-6,-19037877553598949,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,-2,378471719733521554]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L14838S11O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 14838 16 0,.corner [1,72057594037927936,6,0,9,2,1,8,12,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,-10708440859451630]⟩
def localLedger : Ledger := fun key => if key = (768,14838,16,0) then some [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L14838S16O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 14838 17 0,.corner [1,72057594037927936,6,0,9,2,1,8,12,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,-10708440859451630]⟩
def localLedger : Ledger := fun key => if key = (768,14838,17,0) then some [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L14838S17O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,2,7,1,12,2,2,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,9,0,9,6,2,7,1,11,4,12,2,0,4,1,1,9,1,0,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,6,2,1,4,0] [0],.corner [1,72057594037927936,7,0,9,6,2,7,1,12,2,2,6,1,1,2,1,0,0] [0],.land 768 14855 0 0],[0,1,-3,3537118876014220,0,2,-3,3537118876014220,-2,371397481981493114,3,4,-7,-14197298786270232,-6,-12947149970028009,0,0,1,-3,3537118876014220,-2,371397481981493114,-4,-8836290170898073]⟩
def localLedger : Ledger := fun key => if key = (768,14855,0,0) then some [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8836290170898073),(-11301783264886261,-10763603109415486),(-12947149970028009,-10878787173485114),(-14197298786270232,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L14855S0O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,6,2,1,12,2,2,5,1,1,2,1,0,0] [12,0,10,6,0,0,0],.corner [1,72057594037927936,7,0,9,6,2,7,1,12,2,2,5,1,1,2,1,0,0] [0],.land 768 14855 1 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,12,2,2,6,1,1,2,1,0,0] [0]],[0,1,2,3,-9,-247298059858466,-7,-14633977894203240,-6,-13156163109598184,0,-4,-8632813936853772]⟩
def localLedger : Ledger := fun key => if key = (768,14855,1,0) then some [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8632813936853772),(-11839963420357035,-11301783264886261),(-13156163109598184,-10878787173485114),(-14633977894203240,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-247298059858466)] else (none)
end FifthStrict.CloudRoute.Crop.P768L14855S1O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,1,12,0] [0],.corner [1,72057594037927936,7,0,9,6,2,7,1,12,2,2,5,1,1,2,1,0,0] [0],.land 768 14855 2 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,12,2,2,6,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,9,6,2,1,8,12,2,2,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,9,6,2,1,12,2,2,5,1,1,2,1,0,0] [0]],[0,1,2,3,-9,-711844001133763,4,-7,-13060265981148747,-7,-15011101400663902,-6,-13238468734660186,5,-4,-8552325604313406]⟩
def localLedger : Ledger := fun key => if key = (768,14855,2,0) then some [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8552325604313406),(-12378143575827809,-11839963420357035),(-13238468734660186,-10878787173485114),(-15011101400663902,-13060265981148747),(-5439393586742557,-2719696793371279),(-2152720621883098,-711844001133763)] else (none)
end FifthStrict.CloudRoute.Crop.P768L14855S2O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,2,7,1,12,2,2,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,9,0,9,6,2,7,1,11,4,12,2,0,4,1,1,9,1,0,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,0,9,5,6,2,7,1,12,2,2,6,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,0,6,2,1,4,0] [0]],[0,1,-3,3537118876014220,2,3,-3,3537118876014220,-2,371397481981493114]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L14855S3O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,6,2,1,12,2,2,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,9,6,2,1,12,2,2,5,1,1,2,1,0,0] [12,0,10,0,0]],[0,1,-2,371397481981493114]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L14855S4O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,6,2,1,12,2,2,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,9,6,2,1,11,12,2,2,5,1,1,2,1,0,0] [10,5,0,2,0,6,0,1,9,0,0,0,0],.corner [1,72057594037927936,4,0,2,1,4,0] [0]],[0,1,-3,3537118876014220,0,2,1,-1,57772941641565597,-3,3537118876014220,-2,371397481981493114]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L14855S5O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,1,12,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,0,9,6,2,1,11,12,2,2,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,9,5,6,2,1,11,12,2,3,7,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,9,6,2,1,11,12,2,2,5,1,1,2,1,0,0] [10,6,0,0,0],.corner [1,72057594037927936,5,0,6,2,1,4,0] [0],.corner [1,72057594037927936,6,0,9,6,2,1,12,2,2,5,1,1,2,1,0,0] [5,0,0],.corner [1,72057594037927936,8,0,9,5,6,2,1,11,12,2,2,6,1,1,6,1,0,0] [5,0,10,6,0,1,2,0,12,0,0,0,0],.corner [1,72057594037927936,8,0,9,5,6,2,1,11,12,2,2,6,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,0,9,6,2,1,11,12,2,2,5,1,1,2,1,0,0] [10,6,0,1,5,0,9,0,0,0,0]],[0,1,2,3,4,5,-5,-11301783264886261,-6,-13598483966856393,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,6,1,7,8,9,5,-5,-11301783264886261,-6,-13598483966856393,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,-2,378471719733521554]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L14855S7O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0019 : List (Ledger × CropRoute.Packet × Box) := [(P768L14838S4O0.localLedger,P768L14838S4O0.packet,P768L14838S4O0.box),(P768L14838S5O0.localLedger,P768L14838S5O0.packet,P768L14838S5O0.box),(P768L14838S6O0.localLedger,P768L14838S6O0.packet,P768L14838S6O0.box),(P768L14838S8O0.localLedger,P768L14838S8O0.packet,P768L14838S8O0.box),(P768L14838S9O0.localLedger,P768L14838S9O0.packet,P768L14838S9O0.box),(P768L14838S10O0.localLedger,P768L14838S10O0.packet,P768L14838S10O0.box),(P768L14838S11O0.localLedger,P768L14838S11O0.packet,P768L14838S11O0.box),(P768L14838S16O0.localLedger,P768L14838S16O0.packet,P768L14838S16O0.box),(P768L14838S17O0.localLedger,P768L14838S17O0.packet,P768L14838S17O0.box),(P768L14855S0O0.localLedger,P768L14855S0O0.packet,P768L14855S0O0.box),(P768L14855S1O0.localLedger,P768L14855S1O0.packet,P768L14855S1O0.box),(P768L14855S2O0.localLedger,P768L14855S2O0.packet,P768L14855S2O0.box),(P768L14855S3O0.localLedger,P768L14855S3O0.packet,P768L14855S3O0.box),(P768L14855S4O0.localLedger,P768L14855S4O0.packet,P768L14855S4O0.box),(P768L14855S5O0.localLedger,P768L14855S5O0.packet,P768L14855S5O0.box),(P768L14855S7O0.localLedger,P768L14855S7O0.packet,P768L14855S7O0.box)]
private theorem batchOK_Part0768Block0019 : CropRoute.batchPackets batchRows_Part0768Block0019 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L14838S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14838S4O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14838S5O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14838S6O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14838S8O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14838S9O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14838S10O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14838S11O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14838S16O0
namespace FifthStrict.CloudRoute.Crop.P768L14838S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14838S17O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14855S0O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14855S1O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14855S2O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14855S3O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14855S4O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14855S5O0
namespace FifthStrict.CloudRoute.Crop.P768L14855S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0019 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0019 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L14855S7O0
