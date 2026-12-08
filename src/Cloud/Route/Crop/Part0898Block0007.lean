import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P898L2122S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,11,6,2,1,9,10,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,11,6,2,1,9,10,1,1,0] [0],.corner [3,28211535584464640,6,6,2,1,9,10,11,0,35132835829885440,4,0,2,1,4,0,8713222623577856,5,11,6,2,1,10,0] [10,0,0],.corner [1,72057594037927936,6,11,6,2,1,9,10,1,1,0] [10,5,0,0,0],.corner [1,72057594037927936,7,11,6,2,1,9,8,10,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,11,6,2,1,9,10,1,1,0] [10,0,0],.corner [1,72057594037927936,7,11,6,2,7,1,9,10,1,1,0] [0],.corner [1,72057594037927936,7,11,6,2,1,9,8,10,1,1,0] [0],.corner [1,72057594037927936,6,11,6,2,1,9,10,1,1,0] [10,5,0,2,0,9,0,0,0]],[0,1,1,2,3,-5,-4843621399236970,-8,-8159090380113836,-5,-5381801554707744,-1,57772941641565597,4,-4,-13598483966856393,0,1,5,6,2,7,8,-7,-6458161865649292,-6,-19037877553598949,-5,-4843621399236970,-8,-8159090380113836,-5,-5381801554707744,-1,57772941641565597,9,-4,-13598483966856393,-2,350174768725407793]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P898L2122S8O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,1,8,5,10,2,0,3,1,1,2,1,0,0] [6,0,0],.land 898 2122 10 0,.corner [1,72057594037927936,6,11,2,1,8,5,10,1,1,0] [0]],[0,1,2,-7,-2010059556054926,-5,-5123760428154162]⟩
def localLedger : Ledger := fun key => if key = (898,2122,10,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5123760428154162,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2010059556054926),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2122S10O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,1,9,10,4,2,0,3,1,1,2,1,0,0] [0],.land 898 2122 13 0],[0,1,-7,-8362826381784643]⟩
def localLedger : Ledger := fun key => if key = (898,2122,13,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8362826381784643,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2122S13O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2122 15 0,.corner [1,72057594037927936,7,0,2,1,9,8,5,4,1,1,0] [0]],[0,1,-7,-1218920496138065]⟩
def localLedger : Ledger := fun key => if key = (898,2122,15,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-1218920496138065),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2122S15O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,1,9,10,5,2,0,3,1,1,6,1,0,0] [0],.land 898 2122 16 0],[0,1,-5,-6101051635356725]⟩
def localLedger : Ledger := fun key => if key = (898,2122,16,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6101051635356725,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2122S16O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,1,9,10,5,2,0,3,1,1,6,1,0,0] [0],.land 898 2122 17 0],[0,1,-5,-6305132432615004]⟩
def localLedger : Ledger := fun key => if key = (898,2122,17,0) then some [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6305132432615004,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2122S17O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2122 20 0,.corner [1,72057594037927936,8,0,2,1,9,8,5,10,11,2,0,4,1,1,2,1,0,0] [0]],[0,1,-7,-790024328937093]⟩
def localLedger : Ledger := fun key => if key = (898,2122,20,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-790024328937093),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2122S20O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,6,2,1,8,10,2,0,3,1,1,6,1,0,0] [0],.land 898 2122 22 0,.corner [1,72057594037927936,6,11,6,2,1,8,10,1,3,0] [0]],[0,1,2,-7,-5000448988052995,-5,-6389068000454144]⟩
def localLedger : Ledger := fun key => if key = (898,2122,22,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6389068000454144,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5000448988052995),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2122S22O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,11,6,2,1,9,8,10,2,1,4,1,1,2,1,0,0] [6,10,9,0,2,0,0,0,0],.corner [1,72057594037927936,7,11,6,2,1,9,8,10,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,11,6,2,1,9,8,10,2,1,4,1,1,2,1,0,0] [6,9,0,10,0,0,0]],[0,1,-1,57772941641565597,2,-4,-13598483966856393,3,-2,357249006477436233]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P898L2122S23O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2122 24 0,.corner [1,72057594037927936,5,11,2,1,8,10,0] [0]],[0,1,-7,-4352740569068630]⟩
def localLedger : Ledger := fun key => if key = (898,2122,24,0) then some [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4352740569068630),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2122S24O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,6,2,1,8,10,2,0,3,1,1,6,1,0,0] [0],.land 898 2122 25 0,.corner [1,72057594037927936,5,11,2,1,8,10,0] [0]],[0,1,2,-7,-5667500547580902,-5,-5835118761104109]⟩
def localLedger : Ledger := fun key => if key = (898,2122,25,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5835118761104109,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5667500547580902),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2122S25O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2122 27 0,.corner [1,72057594037927936,9,5,0,6,2,1,9,8,10,4,2,1,5,1,1,6,1,0,2,1,4,1,1,10,1,0,0] [0]],[0,1,-7,-4383981859539714]⟩
def localLedger : Ledger := fun key => if key = (898,2122,27,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4383981859539714),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2122S27O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2122 28 0,.corner [1,72057594037927936,8,0,6,2,1,9,8,10,5,2,0,4,1,1,6,1,0,0] [0]],[0,1,-7,-4485750240751360]⟩
def localLedger : Ledger := fun key => if key = (898,2122,28,0) then some [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4485750240751360),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2122S28O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S30O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2122 30 0,.corner [1,72057594037927936,7,0,2,1,9,8,10,11,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-4646835712799089]⟩
def localLedger : Ledger := fun key => if key = (898,2122,30,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4646835712799089),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2122S30O0
namespace FifthStrict.CloudRoute.Crop.P898L2134S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,5,6,7,1,9,10,1,3,0] [0],.land 898 2134 0 0],[0,1,-7,-11176373507646710]⟩
def localLedger : Ledger := fun key => if key = (898,2134,0,0) then some [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-11176373507646710,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2134S0O0
namespace FifthStrict.CloudRoute.Crop.P898L2134S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,5,6,7,1,9,10,1,3,0] [0],.land 898 2134 1 0,.corner [1,72057594037927936,8,11,5,6,2,7,1,9,10,2,0,4,1,1,5,1,0,0] [0]],[0,1,2,-9,4278188341125110,-7,-11616881756126894]⟩
def localLedger : Ledger := fun key => if key = (898,2134,1,0) then some [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-11616881756126894,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4278188341125110)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2134S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0898Block0007 : List (Ledger × CropRoute.Packet × Box) := [(P898L2122S8O0.localLedger,P898L2122S8O0.packet,P898L2122S8O0.box),(P898L2122S10O0.localLedger,P898L2122S10O0.packet,P898L2122S10O0.box),(P898L2122S13O0.localLedger,P898L2122S13O0.packet,P898L2122S13O0.box),(P898L2122S15O0.localLedger,P898L2122S15O0.packet,P898L2122S15O0.box),(P898L2122S16O0.localLedger,P898L2122S16O0.packet,P898L2122S16O0.box),(P898L2122S17O0.localLedger,P898L2122S17O0.packet,P898L2122S17O0.box),(P898L2122S20O0.localLedger,P898L2122S20O0.packet,P898L2122S20O0.box),(P898L2122S22O0.localLedger,P898L2122S22O0.packet,P898L2122S22O0.box),(P898L2122S23O0.localLedger,P898L2122S23O0.packet,P898L2122S23O0.box),(P898L2122S24O0.localLedger,P898L2122S24O0.packet,P898L2122S24O0.box),(P898L2122S25O0.localLedger,P898L2122S25O0.packet,P898L2122S25O0.box),(P898L2122S27O0.localLedger,P898L2122S27O0.packet,P898L2122S27O0.box),(P898L2122S28O0.localLedger,P898L2122S28O0.packet,P898L2122S28O0.box),(P898L2122S30O0.localLedger,P898L2122S30O0.packet,P898L2122S30O0.box),(P898L2134S0O0.localLedger,P898L2134S0O0.packet,P898L2134S0O0.box),(P898L2134S1O0.localLedger,P898L2134S1O0.packet,P898L2134S1O0.box)]
private theorem batchOK_Part0898Block0007 : CropRoute.batchPackets batchRows_Part0898Block0007 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P898L2122S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S8O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S10O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S13O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S15O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S16O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S17O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S20O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S22O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S23O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S24O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S25O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S27O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S28O0
namespace FifthStrict.CloudRoute.Crop.P898L2122S30O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2122S30O0
namespace FifthStrict.CloudRoute.Crop.P898L2134S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2134S0O0
namespace FifthStrict.CloudRoute.Crop.P898L2134S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0007 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0007 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2134S1O0
