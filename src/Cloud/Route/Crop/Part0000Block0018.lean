import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P0L8524S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,10,1,0] [0],.land 0 8524 11 0],[0,1,-5,-15530307350472609]⟩
def localLedger : Ledger := fun key => if key = (0,8524,11,0) then some [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530307350472609,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8524S11O0
namespace FifthStrict.CloudRoute.Crop.P0L8524S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(42445426512170641,56593902016227522),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [4,31158108213027328,6,10,1,4,0,9,2,2,1,4,1,1,4,1,0,0,12588325567341568,7,10,1,11,4,0,9,2,2,0,2,1,1,1,1,0,2,0,3,1,1,4,1,0,0,19353027194168832,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0,8958133063390208,6,9,2,10,1,11,0,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0]],[0,1,-4,-16318180760227671,1,-2,49519664264199081]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L8524S12O0
namespace FifthStrict.CloudRoute.Crop.P0L8524S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,5,10,1,4,2,0,3,1,1,9,1,0,0] [0],.land 0 8524 13 0],[0,1,-7,-14064527625223767]⟩
def localLedger : Ledger := fun key => if key = (0,8524,13,0) then some [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14064527625223767,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8524S13O0
namespace FifthStrict.CloudRoute.Crop.P0L8524S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(42445426512170641,56593902016227522),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [4,31158108213027328,6,10,1,4,0,9,2,2,1,4,1,1,4,1,0,0,12588325567341568,7,10,1,11,4,0,9,2,2,0,2,1,1,1,1,0,2,0,3,1,1,4,1,0,0,19353027194168832,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0,8958133063390208,6,9,2,10,1,11,0,2,2,5,1,1,1,1,0,0] [10,0,4,0,0],.corner [4,31158108213027328,6,10,1,4,0,9,2,2,1,4,1,1,4,1,0,0,12588325567341568,7,10,1,11,4,0,9,2,2,0,2,1,1,1,1,0,2,0,3,1,1,4,1,0,0,19353027194168832,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0,8958133063390208,6,9,2,10,1,11,0,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,4,0,9,2,10,1,0] [0]],[0,1,1,1,2,-9,-5381801554707744,1,2,-9,-5381801554707744,-6,-16318180760227671,-1,61310060517579817,-9,-6458161865649292,-4,-16318180760227671,0,1,1,1,2,-9,-5381801554707744,1,2,-9,-5381801554707744,-6,-16318180760227671,-1,61310060517579817,-9,-6458161865649292,-4,-16318180760227671,-2,49519664264199081]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L8524S14O0
namespace FifthStrict.CloudRoute.Crop.P0L8524S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(42445426512170641,56593902016227522),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [4,31158108213027328,6,10,1,4,0,9,2,2,1,4,1,1,4,1,0,0,12588325567341568,7,10,1,11,4,0,9,2,2,0,2,1,1,1,1,0,2,0,3,1,1,4,1,0,0,19353027194168832,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0,8958133063390208,6,9,2,10,1,11,0,2,2,5,1,1,1,1,0,0] [10,0,4,0,0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,6,0,9,2,10,1,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-4,-16318180760227671,0,2,-4,-16318180760227671,-2,49519664264199081]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L8524S16O0
namespace FifthStrict.CloudRoute.Crop.P0L8524S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,6,10,1,7,2,0,3,1,1,9,1,0,0] [0],.land 0 8524 17 0],[0,1,-5,-15530272762827470]⟩
def localLedger : Ledger := fun key => if key = (0,8524,17,0) then some [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8524S17O0
namespace FifthStrict.CloudRoute.Crop.P0L8552S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-13454503886769358,-12916323731298583),(-12238635570170754,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,2,6,1,0] [0],.corner [1,72057594037927936,6,0,5,2,10,1,12,0] [0],.corner [1,72057594037927936,8,0,5,2,6,10,1,4,12,2,0,4,1,1,5,1,0,0] [0]],[0,1,2,-3,5305678314021330,-2,26528391570106650]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L8552S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8552S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-13992684042240132,-13454503886769358),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,5,2,1,0] [0],.corner [1,72057594037927936,7,0,5,2,6,10,1,12,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,9,5,2,10,1,7,4,1,4,0] [0],.land 0 8552 1 0,.corner [1,72057594037927936,7,0,5,2,6,10,1,12,0] [0],.corner [1,72057594037927936,6,0,5,2,10,1,12,1,1,0] [0],.corner [1,72057594037927936,5,0,5,2,6,1,0] [0]],[0,1,2,3,4,-9,-2870412096773038,-9,-4064054068346659,5,-8,-1086725075267964,-7,-14188868768343735,-6,-12202532733973915,6,-4,-9564450173049844]⟩
def localLedger : Ledger := fun key => if key = (0,8552,1,0) then some [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-10878787173485114,-9564450173049844),(-13992684042240132,-13454503886769358),(-12202532733973915,-10878787173485114),(-14188868768343735,-12916323731298583),(-2719696793371279,-1086725075267964),(-4064054068346659,-2870412096773038)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8552S1O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-12378143575827809),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,2,10,1,8,4,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,5,2,6,10,1,8,4,2,0,4,1,1,5,1,0,0] [0]],[0,0,1,0,-7,-10763603109415486,-3,3537118876014220,-2,10611356628042660]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L8569S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,2,10,1,8,0] [0],.land 0 8569 1 0,.corner [1,72057594037927936,6,0,5,2,10,1,8,1,5,0] [0],.corner [1,72057594037927936,5,0,5,2,1,4,0] [0]],[0,1,2,-7,-10918210603759203,-6,-20728503993843890,3,-5,-10792738876988781]⟩
def localLedger : Ledger := fun key => if key = (0,8569,1,0) then some [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10792738876988781),(-20728503993843890,-16318180760227671),(-12916323731298583,-10918210603759203),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8569S1O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,6,10,1,4,2,0,3,1,1,5,1,0,0] [0],.land 0 8569 2 0],[0,1,-7,-16287281743328266]⟩
def localLedger : Ledger := fun key => if key = (0,8569,2,0) then some [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16287281743328266,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8569S2O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 8569 4 0,.corner [1,72057594037927936,7,0,5,2,10,1,7,8,1,5,0] [0]],[0,1,-7,-8792490682938058]⟩
def localLedger : Ledger := fun key => if key = (0,8569,4,0) then some [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8792490682938058),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8569S4O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 8569 5 0,.corner [1,72057594037927936,8,0,5,2,10,1,7,8,4,2,0,4,1,1,5,1,0,0] [0]],[0,1,-7,-9493534691877417]⟩
def localLedger : Ledger := fun key => if key = (0,8569,5,0) then some [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9493534691877417),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8569S5O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 8569 6 0,.corner [1,72057594037927936,7,0,5,2,10,1,7,8,1,5,0] [0]],[0,1,-7,-9364076018428876]⟩
def localLedger : Ledger := fun key => if key = (0,8569,6,0) then some [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9364076018428876),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8569S6O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,6,10,1,4,2,0,3,1,1,5,1,0,0] [0],.land 0 8569 7 0],[0,1,-7,-16204645373909630]⟩
def localLedger : Ledger := fun key => if key = (0,8569,7,0) then some [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16204645373909630,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8569S7O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 8569 12 0,.corner [1,72057594037927936,6,0,2,10,1,7,8,0] [0]],[0,1,-7,-8748235790983725]⟩
def localLedger : Ledger := fun key => if key = (0,8569,12,0) then some [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8748235790983725),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8569S12O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0000Block0018 : List (Ledger × CropRoute.Packet × Box) := [(P0L8524S11O0.localLedger,P0L8524S11O0.packet,P0L8524S11O0.box),(P0L8524S12O0.localLedger,P0L8524S12O0.packet,P0L8524S12O0.box),(P0L8524S13O0.localLedger,P0L8524S13O0.packet,P0L8524S13O0.box),(P0L8524S14O0.localLedger,P0L8524S14O0.packet,P0L8524S14O0.box),(P0L8524S16O0.localLedger,P0L8524S16O0.packet,P0L8524S16O0.box),(P0L8524S17O0.localLedger,P0L8524S17O0.packet,P0L8524S17O0.box),(P0L8552S0O0.localLedger,P0L8552S0O0.packet,P0L8552S0O0.box),(P0L8552S1O0.localLedger,P0L8552S1O0.packet,P0L8552S1O0.box),(P0L8569S0O0.localLedger,P0L8569S0O0.packet,P0L8569S0O0.box),(P0L8569S1O0.localLedger,P0L8569S1O0.packet,P0L8569S1O0.box),(P0L8569S2O0.localLedger,P0L8569S2O0.packet,P0L8569S2O0.box),(P0L8569S4O0.localLedger,P0L8569S4O0.packet,P0L8569S4O0.box),(P0L8569S5O0.localLedger,P0L8569S5O0.packet,P0L8569S5O0.box),(P0L8569S6O0.localLedger,P0L8569S6O0.packet,P0L8569S6O0.box),(P0L8569S7O0.localLedger,P0L8569S7O0.packet,P0L8569S7O0.box),(P0L8569S12O0.localLedger,P0L8569S12O0.packet,P0L8569S12O0.box)]
private theorem batchOK_Part0000Block0018 : CropRoute.batchPackets batchRows_Part0000Block0018 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P0L8524S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8524S11O0
namespace FifthStrict.CloudRoute.Crop.P0L8524S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8524S12O0
namespace FifthStrict.CloudRoute.Crop.P0L8524S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8524S13O0
namespace FifthStrict.CloudRoute.Crop.P0L8524S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8524S14O0
namespace FifthStrict.CloudRoute.Crop.P0L8524S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8524S16O0
namespace FifthStrict.CloudRoute.Crop.P0L8524S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8524S17O0
namespace FifthStrict.CloudRoute.Crop.P0L8552S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8552S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8552S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8552S1O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8569S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8569S1O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8569S2O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8569S4O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8569S5O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8569S6O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8569S7O0
namespace FifthStrict.CloudRoute.Crop.P0L8569S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0018 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0018 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8569S12O0
