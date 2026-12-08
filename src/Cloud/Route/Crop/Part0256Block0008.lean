import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L6405S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,2,1,12,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,8,0,9,7,8,2,1,11,12,2,3,5,1,1,2,1,0,2,1,6,1,1,12,1,2,0,3,1,1,12,1,0,0,0] [0],.corner [1,72057594037927936,7,0,7,8,2,1,11,12,1,3,0] [0],.corner [1,72057594037927936,8,0,9,8,2,5,1,11,12,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,8,2,1,11,12,1,1,0] [10,1,0,0,0],.corner [1,72057594037927936,7,0,7,8,2,1,11,12,2,2,6,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,7,8,2,1,11,12,0,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,9,8,2,1,11,12,2,2,6,1,1,2,1,0,0] [10,1,0,0,0],.corner [1,72057594037927936,9,0,9,7,8,2,5,1,11,12,2,0,5,1,1,9,1,2,2,5,1,1,8,1,0,0,0] [0],.corner [3,40390557824967936,4,0,2,1,4,0,26306035905940992,6,8,2,1,11,12,0,0,5361000307019008,6,1,12,0,9,8,2,0] [0]],[0,1,2,3,0,4,5,-7,-15069044353181680,-5,-11301783264886261,-6,-19037877553598949,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,0,1,6,7,8,9,10,-7,-15069044353181680,-5,-11301783264886261,-6,-19037877553598949,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,-2,152096111668611465]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L6405S14O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,2,5,1,12,2,2,6,1,1,2,1,0,0] [0],.land 256 6405 16 0],[0,1,-7,-16891559609234092]⟩
def localLedger : Ledger := fun key => if key = (256,6405,16,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-16891559609234092,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6405S16O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 6405 17 0,.corner [1,72057594037927936,7,0,9,8,2,1,6,12,2,2,5,1,1,2,1,0,0] [0]],[0,1,-7,-9822218201322021]⟩
def localLedger : Ledger := fun key => if key = (256,6405,17,0) then some [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9822218201322021),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6405S17O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,2,1,6,12,2,2,5,1,1,2,1,0,0] [0],.land 256 6405 18 0],[0,1,0,-7,-10873003830987629,-6,-15438552813104413]⟩
def localLedger : Ledger := fun key => if key = (256,6405,18,0) then some [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-15438552813104413,-10878787173485114),(-12916323731298583,-10873003830987629),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6405S18O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 6405 19 0,.corner [1,72057594037927936,6,0,9,2,1,6,12,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,-10547569398458194]⟩
def localLedger : Ledger := fun key => if key = (256,6405,19,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10547569398458194),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6405S19O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,8,5,1,12,4,2,0,3,1,1,7,1,0,0] [0],.land 256 6405 20 0],[0,1,-7,-16763566587248282]⟩
def localLedger : Ledger := fun key => if key = (256,6405,20,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16763566587248282,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6405S20O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,1,12,4,2,0,3,1,1,7,1,0,0] [0],.land 256 6405 22 0],[0,1,-7,-15248454071393253]⟩
def localLedger : Ledger := fun key => if key = (256,6405,22,0) then some [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-15248454071393253,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6405S22O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,12,0] [0],.corner [1,72057594037927936,5,0,7,8,1,12,0] [0],.land 256 6405 23 0],[0,1,2,-7,-15300348509467488,-5,-12796616612051194]⟩
def localLedger : Ledger := fun key => if key = (256,6405,23,0) then some [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12796616612051194,-10763603109415486),(-21757574346970227,-16318180760227671),(-15300348509467488,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6405S23O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,8,1,12,0] [0],.land 256 6405 25 0],[0,1,-7,-16489220988891738]⟩
def localLedger : Ledger := fun key => if key = (256,6405,25,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16489220988891738,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6405S25O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,8,1,12,0] [0],.land 256 6405 26 0],[0,1,-7,-16276643160144507]⟩
def localLedger : Ledger := fun key => if key = (256,6405,26,0) then some [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16276643160144507,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6405S26O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,0,9,2,1,12,0] [0],.corner [1,72057594037927936,7,0,9,2,8,1,12,4,2,2,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,12,0] [0],.corner [1,72057594037927936,6,0,9,2,8,1,12,2,2,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,2,8,1,12,0] [0],.corner [1,72057594037927936,6,9,2,8,1,12,0,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,0,2,8,10,1,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,9,2,8,1,12,2,2,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,8,1,11,12,4,2,2,6,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,2,1,11,12,0] [0],.corner [1,72057594037927936,7,0,9,2,8,1,11,12,2,2,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,9,2,8,1,11,12,0,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,9,0,9,2,8,1,11,6,12,4,2,1,6,1,1,2,1,2,2,5,1,1,1,1,0,0,0] [0],.corner [1,72057594037927936,6,0,2,8,1,11,12,0] [0],.corner [1,72057594037927936,5,9,2,1,11,12,0] [0],.corner [1,72057594037927936,8,0,9,2,8,1,11,6,12,2,2,6,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,8,1,11,12,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,9,2,8,1,11,12,0,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,2,8,1,11,12,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,1,11,12,0,1,1,0] [0],.corner [1,72057594037927936,8,0,9,2,8,1,11,12,4,2,2,5,1,1,8,1,0,2,0,3,1,1,12,1,0,0] [0],.corner [1,72057594037927936,5,0,2,8,1,4,0] [0],.corner [1,72057594037927936,8,9,2,8,1,11,6,12,0,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,9,2,8,1,11,12,0,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,2,8,1,11,12,0,1,1,0] [0],.corner [1,72057594037927936,9,0,9,2,8,1,11,6,12,4,2,1,6,1,1,2,1,2,1,4,1,1,8,1,0,0,0] [0],.corner [1,72057594037927936,7,9,2,8,1,11,12,0,1,1,0] [10,6,0,5,9,0,0,0,0],.corner [1,72057594037927936,9,9,2,8,1,11,6,4,12,0,2,0,5,1,1,2,1,2,2,5,1,1,1,1,0,0,0] [0],.corner [1,72057594037927936,8,0,9,2,8,1,11,6,4,2,2,6,1,1,8,1,0,0] [0],.corner [1,72057594037927936,9,9,2,8,1,11,6,4,12,0,2,0,5,1,1,2,1,2,1,4,1,1,8,1,0,0,0] [0]],[0,1,2,3,4,0,5,6,7,-8,-4079545190056918,8,-2,164476027734661235,-4,-17678029156913310,8,-6,-12238635570170754,-1,58362461454234633,-7,-15069044353181680,-5,-11301783264886261,-4,-19037877553598949,-5,-11839963420357035,-1,57772941641565597,0,9,10,11,0,12,13,14,-9,-1076360310941549,-8,-4079545190056918,15,16,17,-9,-1076360310941549,-8,-4079545190056918,-4,-17678029156913310,11,12,16,17,-9,-1076360310941549,-8,-4079545190056918,-4,-17678029156913310,-2,164476027734661235,11,12,16,17,-9,-1076360310941549,-8,-4079545190056918,-4,-17678029156913310,16,-2,164476027734661235,-6,-12238635570170754,18,13,19,-9,-1076360310941549,-8,-4079545190056918,20,16,17,-9,-1076360310941549,-8,-4079545190056918,-4,-17678029156913310,21,12,16,17,-9,-1076360310941549,-8,-4079545190056918,-4,-17678029156913310,-2,164476027734661235,21,18,16,17,-9,-1076360310941549,-8,-4079545190056918,-4,-17678029156913310,16,-2,164476027734661235,-6,-12238635570170754,-5,-12109053498092422,-1,58362461454234633,-7,-15069044353181680,-5,-12378143575827809,-4,-19037877553598949,22,11,0,22,23,24,-9,-1076360310941549,13,17,-9,-1076360310941549,-8,-4079545190056918,-4,-17678029156913310,22,12,13,17,-9,-1076360310941549,-8,-4079545190056918,-4,-17678029156913310,-2,164476027734661235,21,25,26,17,-9,-1076360310941549,-8,-4079545190056918,-4,-17678029156913310,16,-2,164476027734661235,-6,-12238635570170754,22,23,24,-9,-1076360310941549,13,17,-9,-1076360310941549,-8,-4079545190056918,-4,-17678029156913310,22,27,26,17,-9,-1076360310941549,-8,-4079545190056918,-4,-17678029156913310,-2,164476027734661235,22,-6,-12238635570170754,-5,-11570873342621648,-1,58362461454234633,-7,-15069044353181680,21,0,22,28,24,-9,-1076360310941549,29,17,-9,-1076360310941549,-8,-4079545190056918,30,24,-9,-1076360310941549,22,-8,-4079545190056918,-2,164476027734661235,-4,-17678029156913310,22,-6,-12238635570170754,-1,58362461454234633,-7,-15069044353181680,-5,-11301783264886261,-4,-19037877553598949,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,5,0,9,10,11,16,-7,-15069044353181680,-5,-12378143575827809,-4,-19037877553598949,21,22,-4,-19037877553598949,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,-2,166244587172668345]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L6405S27O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,2,1,12,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,7,8,2,1,12,0,1,5,0] [0],.land 256 6405 28 0,.corner [1,72057594037927936,7,0,7,8,2,1,11,12,2,2,6,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,9,7,8,2,1,6,12,2,2,6,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,7,8,2,10,1,12,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,0,8,2,1,4,0] [0],.corner [1,72057594037927936,7,0,7,8,2,10,1,12,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,0,7,2,1,4,0] [0]],[0,1,2,3,-9,-694240330910297,4,-7,-13278169586671322,-6,-19437171380305229,5,6,-3,3537118876014220,7,8,-3,3537118876014220,-2,159170349420639905,-5,-11118964501900751,-5,-12692562563956665]⟩
def localLedger : Ledger := fun key => if key = (256,6405,28,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12692562563956665,-11118964501900751),(-19437171380305229,-16318180760227671),(-17221764975064777,-13278169586671322),(-5439393586742557,-2719696793371279),(-2152720621883098,-694240330910297)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6405S28O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S29O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,41682881055868416,4,0,2,1,4,0,30374712982059520,5,0,8,2,1,12,0] [12,0,5,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L6405S29O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S30O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,2,1,12,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,0,7,8,2,1,11,12,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,7,8,2,1,11,12,0,0] [0],.corner [1,72057594037927936,6,0,7,8,1,11,12,1,1,0] [0],.corner [2,40567843125860096,4,0,2,1,4,0,31489750912067840,7,7,8,2,1,11,12,0,0] [10,5,0,1,0,0,0],.corner [1,72057594037927936,7,0,7,8,2,1,11,12,1,1,0] [0],.corner [1,72057594037927936,10,9,7,8,2,1,11,6,4,12,0,2,1,6,1,1,8,1,2,0,3,1,1,8,1,0,0,2,0,3,1,1,4,1,0,0] [0],.corner [1,72057594037927936,8,9,7,8,2,1,11,12,0,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,9,0,7,8,2,1,11,6,4,12,2,1,5,1,1,8,1,0,2,1,4,1,1,4,1,0,0] [0],.corner [1,72057594037927936,7,0,7,8,2,1,11,12,0] [0],.corner [1,72057594037927936,8,0,9,7,8,2,1,11,12,2,2,6,1,1,8,1,0,0] [10,0,0],.corner [2,61036556867633152,7,7,8,2,1,11,12,0,0,11021037170294784,6,0,7,8,2,1,12,0] [0],.corner [2,59791502523153920,6,7,8,1,11,12,0,0,12266091514774016,6,1,12,0,9,7,8,0] [10,6,0,0,0],.corner [1,72057594037927936,7,0,7,8,1,11,6,12,1,1,0] [0],.corner [1,72057594037927936,6,0,7,8,1,11,12,0] [0],.corner [1,72057594037927936,9,9,7,8,1,11,6,4,12,0,2,0,5,1,1,7,1,2,1,4,1,1,8,1,0,0,0] [0],.corner [1,72057594037927936,7,9,7,8,1,11,12,0,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,0,7,8,1,11,6,4,12,2,1,5,1,1,8,1,0,0] [0]],[0,1,2,3,4,5,-7,-15069044353181680,4,1,6,7,8,-9,-1076360310941549,9,10,-9,-1076360310941549,-8,-4079545190056918,7,8,-9,-1076360310941549,9,10,-9,-1076360310941549,-8,-4079545190056918,-2,164476027734661235,-6,-17678029156913310,11,-4,-14958332363542032,-1,58362461454234633,-7,-15069044353181680,-5,-11301783264886261,-6,-19037877553598949,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,0,1,2,3,4,1,2,12,6,13,14,15,-9,-1076360310941549,-8,-4079545190056918,-6,-17678029156913310,-2,168013146610675455,6,-4,-14958332363542032,-5,-11570873342621648,-1,58362461454234633,-7,-15069044353181680,4,1,6,16,17,-9,-1076360310941549,18,15,-9,-1076360310941549,-8,-4079545190056918,13,18,15,-9,-1076360310941549,-8,-4079545190056918,-2,168013146610675455,-6,-17678029156913310,6,-4,-14958332363542032,-1,58362461454234633,-7,-15069044353181680,-5,-11301783264886261,-6,-19037877553598949,-5,-11839963420357035,-1,57772941641565597,-3,3537118876014220,-2,166244587172668345]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L6405S30O0
namespace FifthStrict.CloudRoute.Crop.P256L6412S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,12,0] [0],.corner [1,72057594037927936,7,0,9,2,5,1,11,12,1,3,0] [10,6,0,0,0],.corner [1,72057594037927936,8,0,9,2,8,5,1,11,12,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,0,9,2,5,1,11,12,1,3,0] [10,6,0,5,9,0,0,0,0],.corner [2,47111685437601280,7,5,1,11,12,0,9,2,0,24945908600326656,6,5,1,12,0,9,2,0] [0],.corner [1,72057594037927936,8,0,9,2,8,5,1,11,12,2,0,4,1,1,9,1,0,0] [10,6,0,9,0,0,0],.corner [1,72057594037927936,8,9,2,8,5,1,11,12,0,2,3,7,1,1,1,1,0,0] [10,0,0],.corner [1,72057594037927936,5,0,2,5,1,4,0] [0],.corner [1,72057594037927936,7,9,2,5,1,11,12,0,1,1,0] [10,6,0,12,0,0,0]],[0,1,-3,3537118876014220,0,2,3,4,5,6,-6,-9518938776799475,-4,-14958332363542032,7,8,2,-9,-1076360310941549,-8,-4079545190056918,2,-6,-9518938776799475,9,8,2,-9,-1076360310941549,-8,-4079545190056918,1,-6,-9518938776799475,-4,-14958332363542032,-2,153864671106618575,-1,58362461454234633,-7,-15069044353181680,-3,3537118876014220,-2,152096111668611465]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L6412S0O0
namespace FifthStrict.CloudRoute.Crop.P256L6412S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,5,1,12,2,2,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,0,2,5,1,12,0] [0],.corner [1,72057594037927936,7,0,9,2,5,1,11,12,1,3,0] [10,6,0,5,9,0,0,0,0],.corner [1,72057594037927936,5,0,9,2,1,12,0] [0],.corner [1,72057594037927936,7,0,9,2,5,1,11,12,1,3,0] [10,6,0,0,0],.corner [1,72057594037927936,6,0,9,8,5,1,12,2,2,5,1,1,5,1,0,0] [0],.land 256 6412 1 0,.corner [1,72057594037927936,7,0,9,2,5,1,11,12,2,2,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,5,1,6,12,2,2,5,1,1,5,1,0,0] [0]],[0,1,2,-3,3537118876014220,-2,152096111668611465,0,3,4,-3,3537118876014220,-2,152096111668611465,5,6,7,-9,-687021601139577,8,-7,-13229754089237238,-7,-13902405244397833,0,-6,-9754815527858944,-5,-11741361249827415,-4,-14714252215689313]⟩
def localLedger : Ledger := fun key => if key = (256,6412,1,0) then some [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-14714252215689313,-13598483966856393),(-11741361249827415,-11301783264886261),(-10878787173485114,-9754815527858944),(-13902405244397833,-13229754089237238),(-5439393586742557,-2719696793371279),(-2152720621883098,-687021601139577)] else (none)
end FifthStrict.CloudRoute.Crop.P256L6412S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0008 : List (Ledger × CropRoute.Packet × Box) := [(P256L6405S14O0.localLedger,P256L6405S14O0.packet,P256L6405S14O0.box),(P256L6405S16O0.localLedger,P256L6405S16O0.packet,P256L6405S16O0.box),(P256L6405S17O0.localLedger,P256L6405S17O0.packet,P256L6405S17O0.box),(P256L6405S18O0.localLedger,P256L6405S18O0.packet,P256L6405S18O0.box),(P256L6405S19O0.localLedger,P256L6405S19O0.packet,P256L6405S19O0.box),(P256L6405S20O0.localLedger,P256L6405S20O0.packet,P256L6405S20O0.box),(P256L6405S22O0.localLedger,P256L6405S22O0.packet,P256L6405S22O0.box),(P256L6405S23O0.localLedger,P256L6405S23O0.packet,P256L6405S23O0.box),(P256L6405S25O0.localLedger,P256L6405S25O0.packet,P256L6405S25O0.box),(P256L6405S26O0.localLedger,P256L6405S26O0.packet,P256L6405S26O0.box),(P256L6405S27O0.localLedger,P256L6405S27O0.packet,P256L6405S27O0.box),(P256L6405S28O0.localLedger,P256L6405S28O0.packet,P256L6405S28O0.box),(P256L6405S29O0.localLedger,P256L6405S29O0.packet,P256L6405S29O0.box),(P256L6405S30O0.localLedger,P256L6405S30O0.packet,P256L6405S30O0.box),(P256L6412S0O0.localLedger,P256L6412S0O0.packet,P256L6412S0O0.box),(P256L6412S1O0.localLedger,P256L6412S1O0.packet,P256L6412S1O0.box)]
private theorem batchOK_Part0256Block0008 : CropRoute.batchPackets batchRows_Part0256Block0008 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L6405S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S14O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S16O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S17O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S18O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S19O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S20O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S22O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S23O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S25O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S26O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S27O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S28O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S29O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S29O0
namespace FifthStrict.CloudRoute.Crop.P256L6405S30O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6405S30O0
namespace FifthStrict.CloudRoute.Crop.P256L6412S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6412S0O0
namespace FifthStrict.CloudRoute.Crop.P256L6412S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0008 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0008 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L6412S1O0
