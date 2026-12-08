import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L10227S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,7,8,2,10,1,11,12,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,7,8,2,10,1,11,12,0,2,2,6,1,1,10,1,0,0] [0],.land 256 10227 26 0,.corner [1,72057594037927936,7,0,7,8,2,1,11,12,2,2,6,1,1,2,1,0,0] [0]],[0,1,2,3,-9,-299278246469606,-6,-20205003411430522,-5,-12764256267144701]⟩
def localLedger : Ledger := fun key => if key = (256,10227,26,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12764256267144701,-10763603109415486),(-20205003411430522,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-299278246469606)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10227S26O0
namespace FifthStrict.CloudRoute.Crop.P256L10227S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,8,2,10,1,12,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,8,0,7,8,2,10,1,11,12,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,7,8,2,10,1,11,12,0,2,2,6,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,0,7,2,1,4,0] [0],.corner [1,72057594037927936,7,0,7,8,10,1,11,12,2,0,3,1,1,7,1,0,0] [6,0,5,0,10,12,0,0,0]],[0,1,2,3,2,4,-5,-11301783264886261,-6,-19037877553598949,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,5,-2,166244587172668345]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L10227S27O0
namespace FifthStrict.CloudRoute.Crop.P256L10227S32O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 10227 32 0,.corner [1,72057594037927936,6,0,2,10,1,6,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-10916510765115849]⟩
def localLedger : Ledger := fun key => if key = (256,10227,32,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10916510765115849),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10227S32O0
namespace FifthStrict.CloudRoute.Crop.P256L10227S33O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,2,10,1,6,12,2,0,3,1,1,8,1,0,0] [0],.land 256 10227 33 0,.corner [1,72057594037927936,5,0,8,2,1,6,0] [0]],[0,1,2,-7,-11069794561457091,-6,-15091531366553096]⟩
def localLedger : Ledger := fun key => if key = (256,10227,33,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-15091531366553096,-10878787173485114),(-12916323731298583,-11069794561457091),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10227S33O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,12,0] [0],.corner [1,72057594037927936,5,0,2,5,1,4,0] [0]],[0,1,-3,3537118876014220,0,1,-3,3537118876014220,-2,152096111668611465]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L10235S0O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,1,11,12,1,1,0] [0],.corner [1,72057594037927936,6,0,2,8,5,1,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,8,5,1,11,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,0,2,5,1,4,0] [0],.corner [1,72057594037927936,5,0,2,5,1,12,0] [0],.corner [2,65481199440738816,6,2,5,1,11,12,0,0,6576394597189120,5,0,2,5,1,12,0] [0],.corner [1,72057594037927936,6,0,8,5,1,11,12,1,1,0] [0],.land 256 10235 1 0,.corner [1,72057594037927936,8,0,2,5,10,1,11,6,12,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,0,2,5,1,11,12,1,1,0] [10,6,0,8,0,5,0,0,0]],[0,1,2,3,0,4,-5,-11570873342621648,-1,58362461454234633,-7,-15069044353181680,-3,3537118876014220,-2,152096111668611465,0,5,2,6,-7,-15069044353181680,-3,3537118876014220,-2,152096111668611465,7,8,0,-9,-784998311752948,9,-7,-13229948644741140,-7,-13902371377328635,10,-6,-9755197433107345,-5,-11741331706213859,-4,-14713731959860359]⟩
def localLedger : Ledger := fun key => if key = (256,10235,1,0) then some [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-14713731959860359,-13598483966856393),(-11741331706213859,-11301783264886261),(-10878787173485114,-9755197433107345),(-13902371377328635,-13229948644741140),(-2719696793371279,0),(-2152720621883098,-784998311752948)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10235S1O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,5,1,11,12,2,0,3,1,1,2,1,0,0] [0],.land 256 10235 2 0,.corner [1,72057594037927936,6,0,2,5,1,11,12,2,1,4,1,1,5,1,0,0] [0]],[0,1,2,-9,-638232845368377,-7,-14545784443132399]⟩
def localLedger : Ledger := fun key => if key = (256,10235,2,0) then some [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-14545784443132399,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-638232845368377)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10235S2O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,11,12,1,1,0] [0],.land 256 10235 3 0],[0,1,-7,-16594097214134241]⟩
def localLedger : Ledger := fun key => if key = (256,10235,3,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16594097214134241,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10235S3O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 10235 4 0,.corner [1,72057594037927936,6,0,2,10,1,6,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-10486957432657251]⟩
def localLedger : Ledger := fun key => if key = (256,10235,4,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10486957432657251),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10235S4O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,8,5,1,11,12,4,2,0,3,1,1,2,1,0,2,0,2,1,1,1,1,0,0] [6,0,0],.corner [1,72057594037927936,7,0,2,8,1,11,12,4,2,1,5,1,1,8,1,0,0] [10,6,0,0,0],.corner [1,72057594037927936,7,0,2,8,5,1,11,12,2,0,3,1,1,2,1,0,0] [0],.land 256 10235 5 0,.corner [1,72057594037927936,9,0,2,8,5,10,1,11,6,12,2,0,4,1,1,2,1,0,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,2,5,1,4,0] [0],.corner [1,72057594037927936,5,0,2,8,1,4,0] [0]],[0,1,-2,159170349420639905,2,3,2,-9,-1362707101585108,4,-7,-14060887996148910,-7,-14734177581592681,2,-6,-9737167902503115,5,6,-2,159170349420639905,-5,-11695343829122912,-4,-17757725036063243]⟩
def localLedger : Ledger := fun key => if key = (256,10235,5,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-17757725036063243,-16318180760227671),(-12916323731298583,-11695343829122912),(-10878787173485114,-9737167902503115),(-14734177581592681,-14060887996148910),(-2719696793371279,0),(-2152720621883098,-1362707101585108)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10235S5O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,5,1,11,12,2,0,3,1,1,2,1,0,0] [0],.land 256 10235 6 0],[0,1,-7,-16635624726154239]⟩
def localLedger : Ledger := fun key => if key = (256,10235,6,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16635624726154239,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10235S6O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,8,10,1,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,0,2,1,11,12,0] [0],.corner [1,72057594037927936,7,0,2,8,5,1,11,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,8,1,11,6,12,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,0,2,8,1,11,12,0] [0],.corner [1,72057594037927936,6,0,2,8,1,11,12,1,1,0] [0],.corner [1,72057594037927936,7,0,2,8,1,11,6,12,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,2,8,10,1,11,12,2,0,3,1,1,2,1,0,0] [10,6,0,1,0,5,12,0,0,0,0],.corner [1,72057594037927936,7,0,2,8,5,1,11,12,2,0,3,1,1,2,1,0,0] [6,0,0],.corner [1,72057594037927936,8,0,2,8,1,11,6,12,4,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,2,8,1,11,6,12,1,1,0] [0],.corner [1,72057594037927936,6,0,2,10,1,11,12,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,0,2,8,1,11,12,1,5,0] [0],.corner [1,72057594037927936,5,0,2,10,11,4,0] [0],.corner [1,72057594037927936,8,0,2,8,5,1,11,12,4,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,2,8,1,4,0] [0],.corner [1,72057594037927936,7,0,2,8,1,11,6,4,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,0,2,8,1,11,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,8,1,11,6,4,1,1,0] [0],.corner [1,72057594037927936,6,0,2,8,1,11,12,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,0,2,8,1,11,12,2,1,4,1,1,8,1,0,0] [0]],[0,1,2,3,1,2,4,5,-9,-1076360310941549,6,-6,-9518938776799475,7,5,-9,-1076360310941549,4,5,-9,-1076360310941549,-6,-9518938776799475,-4,-14958332363542032,7,-2,164476027734661235,8,-8,-1359848396685640,-5,-12109053498092422,-1,58362461454234633,-7,-15069044353181680,-5,-12378143575827809,9,-6,-8159090380113836,3,1,10,5,-9,-1076360310941549,6,-6,-9518938776799475,7,5,-9,-1076360310941549,11,5,-9,-1076360310941549,-6,-9518938776799475,-4,-14958332363542032,7,-2,164476027734661235,12,-8,-1359848396685640,10,5,-9,-1076360310941549,6,-6,-9518938776799475,7,13,-9,-1076360310941549,11,5,-9,-1076360310941549,-6,-9518938776799475,-4,-14958332363542032,11,-2,164476027734661235,14,-8,-1359848396685640,-5,-11570873342621648,-1,58362461454234633,-7,-15069044353181680,15,1,16,17,18,-9,-1076360310941549,19,5,-9,-1076360310941549,-6,-9518938776799475,4,-2,164476027734661235,-4,-14958332363542032,14,-8,-1359848396685640,-1,58362461454234633,-7,-15069044353181680,-5,-11301783264886261,6,-6,-8159090380113836,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,0,1,20,21,7,-7,-15069044353181680,-5,-12378143575827809,6,-6,-8159090380113836,21,11,-7,-15069044353181680,16,-5,-11301783264886261,6,-6,-8159090380113836,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,-2,166244587172668345]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L10235S8O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,5,1,11,12,2,0,3,1,1,2,1,0,0] [0],.land 256 10235 9 0],[0,1,-7,-16638525044314265]⟩
def localLedger : Ledger := fun key => if key = (256,10235,9,0) then some [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16638525044314265,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10235S9O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 10235 10 0,.corner [1,72057594037927936,6,0,2,10,1,6,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-11061142606140957]⟩
def localLedger : Ledger := fun key => if key = (256,10235,10,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-11061142606140957),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10235S10O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 10235 11 0,.corner [1,72057594037927936,6,0,2,10,1,6,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-11061142606140957]⟩
def localLedger : Ledger := fun key => if key = (256,10235,11,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-11061142606140957),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10235S11O0
namespace FifthStrict.CloudRoute.Crop.P256L10242S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,12,0] [0],.corner [1,72057594037927936,6,0,2,8,5,1,12,2,0,3,1,1,2,1,0,0] [0],.land 256 10242 1 0,.corner [1,72057594037927936,6,0,2,5,1,6,12,0] [0]],[0,1,2,3,-7,-13007220783297726,-7,-14951137232633359,-5,-12689042550487912]⟩
def localLedger : Ledger := fun key => if key = (256,10242,1,0) then some [(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-12689042550487912,-11839963420357035),(-8159090380113836,-5439393586742557),(-14951137232633359,-13007220783297726),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P256L10242S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0027 : List (Ledger × CropRoute.Packet × Box) := [(P256L10227S26O0.localLedger,P256L10227S26O0.packet,P256L10227S26O0.box),(P256L10227S27O0.localLedger,P256L10227S27O0.packet,P256L10227S27O0.box),(P256L10227S32O0.localLedger,P256L10227S32O0.packet,P256L10227S32O0.box),(P256L10227S33O0.localLedger,P256L10227S33O0.packet,P256L10227S33O0.box),(P256L10235S0O0.localLedger,P256L10235S0O0.packet,P256L10235S0O0.box),(P256L10235S1O0.localLedger,P256L10235S1O0.packet,P256L10235S1O0.box),(P256L10235S2O0.localLedger,P256L10235S2O0.packet,P256L10235S2O0.box),(P256L10235S3O0.localLedger,P256L10235S3O0.packet,P256L10235S3O0.box),(P256L10235S4O0.localLedger,P256L10235S4O0.packet,P256L10235S4O0.box),(P256L10235S5O0.localLedger,P256L10235S5O0.packet,P256L10235S5O0.box),(P256L10235S6O0.localLedger,P256L10235S6O0.packet,P256L10235S6O0.box),(P256L10235S8O0.localLedger,P256L10235S8O0.packet,P256L10235S8O0.box),(P256L10235S9O0.localLedger,P256L10235S9O0.packet,P256L10235S9O0.box),(P256L10235S10O0.localLedger,P256L10235S10O0.packet,P256L10235S10O0.box),(P256L10235S11O0.localLedger,P256L10235S11O0.packet,P256L10235S11O0.box),(P256L10242S1O0.localLedger,P256L10242S1O0.packet,P256L10242S1O0.box)]
private theorem batchOK_Part0256Block0027 : CropRoute.batchPackets batchRows_Part0256Block0027 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L10227S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10227S26O0
namespace FifthStrict.CloudRoute.Crop.P256L10227S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10227S27O0
namespace FifthStrict.CloudRoute.Crop.P256L10227S32O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10227S32O0
namespace FifthStrict.CloudRoute.Crop.P256L10227S33O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10227S33O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10235S0O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10235S1O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10235S2O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10235S3O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10235S4O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10235S5O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10235S6O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10235S8O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10235S9O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10235S10O0
namespace FifthStrict.CloudRoute.Crop.P256L10235S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10235S11O0
namespace FifthStrict.CloudRoute.Crop.P256L10242S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0027 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0027 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L10242S1O0
