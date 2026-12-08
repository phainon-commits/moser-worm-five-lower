import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P2L950S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,5,6,1,11,12,4,2,1,4,1,1,6,1,0,0] [0],.land 2 950 6 0,.corner [1,72057594037927936,5,9,5,1,11,12,0] [0]],[0,1,2,-9,3152292037162188,-7,-12587215802625095]⟩
def localLedger : Ledger := fun key => if key = (2,950,6,0) then some [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-21757574346970227,-16318180760227671),(-12587215802625095,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3152292037162188)] else (none)
end FifthStrict.CloudRoute.Crop.P2L950S6O0
namespace FifthStrict.CloudRoute.Crop.P2L950S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 2 950 7 0,.corner [1,72057594037927936,5,9,5,1,11,12,0] [0],.corner [1,72057594037927936,7,9,2,1,11,7,12,4,2,1,4,1,1,1,1,0,0] [0]],[0,1,-9,3059129494406491,2,-7,-8697982824901674]⟩
def localLedger : Ledger := fun key => if key = (2,950,7,0) then some [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-21757574346970227,-16318180760227671),(-12916323731298583,-8697982824901674),(-8159090380113836,-5439393586742557),(0,3059129494406491)] else (none)
end FifthStrict.CloudRoute.Crop.P2L950S7O0
namespace FifthStrict.CloudRoute.Crop.P2L950S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,5,1,11,12,4,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,9,2,5,1,11,12,2,1,4,1,1,5,1,0,0] [0],.land 2 950 10 0,.corner [1,72057594037927936,6,9,2,5,1,11,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,9,5,1,7,12,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,9,2,5,1,11,12,2,1,4,1,1,5,1,0,0] [10,6,0,0,0],.corner [1,72057594037927936,6,9,2,5,1,11,12,1,1,0] [10,6,0,9,0,0,0],.corner [1,72057594037927936,7,9,2,5,6,1,11,12,1,1,0] [0],.corner [1,72057594037927936,7,9,2,5,1,11,7,12,1,1,0] [0],.corner [1,72057594037927936,7,9,2,5,1,11,4,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,5,1,11,12,1,1,0] [10,0,0],.corner [1,72057594037927936,5,9,2,5,1,4,0] [0],.corner [1,72057594037927936,5,9,5,1,11,12,0] [0],.corner [1,72057594037927936,7,9,2,5,1,11,7,12,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,9,2,5,1,4,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,3,-9,3227712559113866,4,-7,-9580882907370193,-7,-12147237177461090,0,5,6,7,8,9,-7,-10763603109415486,-5,-7053475406568828,-5,-7572611100223348,-1,57772941641565597,-4,-19010959358482171,10,-3,3537118876014220,11,-2,38908307636156421,-6,-11587030456644801,5,12,13,4,-7,-10763603109415486,-4,-19010959358482171,-1,57772941641565597,5,0,1,14,-7,-10763603109415486,-4,-19010959358482171,-1,57772941641565597,-6,-13598483966856393,10,-3,3537118876014220,15,-2,38908307636156421,-5,-6534339712914307,-4,-21703737956736670]⟩
def localLedger : Ledger := fun key => if key = (2,950,10,0) then some [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-21703737956736670,-16318180760227671),(-8610882487532389,-6534339712914307),(-16318180760227671,-11587030456644801),(-12147237177461090,-9580882907370193),(-8159090380113836,-5439393586742557),(0,3227712559113866)] else (none)
end FifthStrict.CloudRoute.Crop.P2L950S10O0
namespace FifthStrict.CloudRoute.Crop.P2L950S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 2 950 11 0,.corner [1,72057594037927936,6,9,5,2,1,11,12,2,0,3,1,1,5,1,0,0] [0]],[0,1,-9,3741954461269300]⟩
def localLedger : Ledger := fun key => if key = (2,950,11,0) then some [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3741954461269300)] else (none)
end FifthStrict.CloudRoute.Crop.P2L950S11O0
namespace FifthStrict.CloudRoute.Crop.P2L950S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,11,12,0] [0],.land 2 950 12 0],[0,1,-7,-12695557277564881]⟩
def localLedger : Ledger := fun key => if key = (2,950,12,0) then some [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12695557277564881,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P2L950S12O0
namespace FifthStrict.CloudRoute.Crop.P2L950S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,11,12,2,1,4,1,1,5,1,0,0] [0],.land 2 950 15 0],[0,1,-7,-12486797060149779]⟩
def localLedger : Ledger := fun key => if key = (2,950,15,0) then some [(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12486797060149779,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P2L950S15O0
namespace FifthStrict.CloudRoute.Crop.P2L950S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(49519664264199081,56593902016227522),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,9,8,2,5,1,12,2,1,4,1,1,2,1,0,0] [10,0,0],.corner [1,72057594037927936,6,8,5,1,11,12,9,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,8,2,5,1,11,7,12,9,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,8,2,5,1,11,12,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,9,8,2,5,1,11,7,12,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,8,5,1,11,7,12,9,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,8,2,5,1,4,0] [0],.corner [1,72057594037927936,5,9,2,1,11,4,0] [0],.corner [1,72057594037927936,7,9,8,2,5,1,11,12,2,1,4,1,1,2,1,0,0] [10,0,0]],[0,1,2,3,-7,-10763603109415486,4,5,-7,-10763603109415486,-6,-19037877553598949,2,6,-7,-10763603109415486,4,5,-7,-10763603109415486,-6,-19037877553598949,-5,-8072702332061615,-4,-19037877553598949,7,2,6,-7,-10763603109415486,4,5,-7,-10763603109415486,-6,-19037877553598949,2,6,-7,-10763603109415486,4,5,-7,-10763603109415486,-6,-19037877553598949,-5,-6996342021120067,-4,-19037877553598949,-5,-7534522176590841,-1,57772941641565597,8,-3,3537118876014220,9,8,-3,3537118876014220,-2,53056783140213301]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P2L950S16O0
namespace FifthStrict.CloudRoute.Crop.P2L950S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,9,2,5,1,11,12,1,1,0] [0],.corner [1,72057594037927936,6,9,2,5,1,11,12,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,9,2,5,1,11,7,12,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,9,2,5,1,11,12,4,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,9,2,5,1,11,7,12,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,9,2,5,1,11,12,2,1,4,1,1,5,1,0,0] [10,6,0,0,0],.corner [1,72057594037927936,7,9,2,5,1,11,4,12,2,0,3,1,1,2,1,0,0] [0],.corner [3,6210513393553664,4,0,2,1,4,0,45578413815724800,5,9,2,1,11,12,0,20268666828649472,5,9,2,5,1,12,0] [10,0,0],.corner [1,72057594037927936,7,9,2,5,1,11,7,12,1,1,0] [0]],[0,1,2,3,-7,-10763603109415486,-4,-19037877553598949,4,2,3,-7,-10763603109415486,-4,-19037877553598949,-5,-8072702332061615,1,-6,-13598483966856393,4,2,5,-7,-10763603109415486,-4,-19037877553598949,4,2,5,-7,-10763603109415486,-4,-19037877553598949,-5,-6996342021120067,6,-6,-13598483966856393,-5,-7534522176590841,-1,57772941641565597,7,-3,3537118876014220,0,8,4,2,9,-7,-10763603109415486,-4,-19037877553598949,-5,-8072702332061615,1,-6,-13598483966856393,4,2,5,-7,-10763603109415486,-4,-19037877553598949,4,2,5,-7,-10763603109415486,-4,-19037877553598949,-5,-6996342021120067,1,-6,-13598483966856393,-5,-7534522176590841,-1,57772941641565597,7,-3,3537118876014220,-2,45982545388184861]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P2L950S17O0
namespace FifthStrict.CloudRoute.Crop.P2L950S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,11,12,2,1,4,1,1,5,1,0,0] [0],.land 2 950 18 0],[0,1,-7,-12299509285182039]⟩
def localLedger : Ledger := fun key => if key = (2,950,18,0) then some [(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12299509285182039,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P2L950S18O0
namespace FifthStrict.CloudRoute.Crop.P2L950S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(49519664264199081,56593902016227522),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,11,12,2,1,4,1,1,5,1,0,0] [0],.land 2 950 19 0],[0,1,-7,-12090852830702352]⟩
def localLedger : Ledger := fun key => if key = (2,950,19,0) then some [(56593902016227524,58951981266903670),(49519664264199081,56593902016227522),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12090852830702352,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P2L950S19O0
namespace FifthStrict.CloudRoute.Crop.P2L950S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,11,12,0] [0],.land 2 950 20 0],[0,1,-7,-12498895530188747]⟩
def localLedger : Ledger := fun key => if key = (2,950,20,0) then some [(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12498895530188747,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P2L950S20O0
namespace FifthStrict.CloudRoute.Crop.P2L959S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,2,1,4,0] [0],.corner [1,72057594037927936,7,9,5,6,1,11,4,12,2,1,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,8,9,5,2,6,1,11,4,12,2,0,3,1,1,5,1,0,2,0,2,1,1,1,1,0,0] [0],.land 2 959 0 0,.corner [1,72057594037927936,8,9,5,2,6,1,11,4,12,2,0,4,1,1,5,1,0,0] [0]],[0,1,2,3,4,-9,2563577170416674,-8,-7505060708692493,-7,-10136488750807161,-6,-19300015514661557]⟩
def localLedger : Ledger := fun key => if key = (2,959,0,0) then some [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-19300015514661557,-16318180760227671),(-10136488750807161,-8610882487532389),(-7505060708692493,-5439393586742557),(0,2563577170416674)] else (none)
end FifthStrict.CloudRoute.Crop.P2L959S0O0
namespace FifthStrict.CloudRoute.Crop.P2L959S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,6,1,11,4,1,2,0] [0],.land 2 959 1 0,.corner [1,72057594037927936,8,9,5,2,6,1,11,12,4,2,0,4,1,1,5,1,0,0] [0]],[0,1,2,-9,3490165772150390,-7,-9655365239447498]⟩
def localLedger : Ledger := fun key => if key = (2,959,1,0) then some [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-9655365239447498,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3490165772150390)] else (none)
end FifthStrict.CloudRoute.Crop.P2L959S1O0
namespace FifthStrict.CloudRoute.Crop.P2L959S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,6,1,11,4,1,2,0] [0],.land 2 959 2 0,.corner [1,72057594037927936,7,9,5,6,1,11,12,4,2,0,3,1,1,5,1,0,0] [0]],[0,1,2,-9,3435619614615559,-7,-11754959958974252]⟩
def localLedger : Ledger := fun key => if key = (2,959,2,0) then some [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-21757574346970227,-16318180760227671),(-11754959958974252,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3435619614615559)] else (none)
end FifthStrict.CloudRoute.Crop.P2L959S2O0
namespace FifthStrict.CloudRoute.Crop.P2L959S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,6,1,11,4,1,2,0] [0],.land 2 959 3 0,.corner [1,72057594037927936,7,9,2,5,6,1,11,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-9,4143536476874255,-7,-11638898233409243]⟩
def localLedger : Ledger := fun key => if key = (2,959,3,0) then some [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11638898233409243,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4143536476874255)] else (none)
end FifthStrict.CloudRoute.Crop.P2L959S3O0
namespace FifthStrict.CloudRoute.Crop.P2L971S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,2,1,11,4,1,2,0] [0],.corner [1,72057594037927936,7,9,5,2,6,1,11,4,1,3,0] [0],.land 2 971 0 0,.corner [1,72057594037927936,7,9,5,2,6,1,11,4,2,0,3,1,1,5,1,0,0] [0]],[0,1,2,3,-9,3451887337045562,-7,-8155300510955411,-6,-21690043410989762]⟩
def localLedger : Ledger := fun key => if key = (2,971,0,0) then some [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-21690043410989762,-16318180760227671),(-8155300510955411,-4305441243766195),(-8159090380113836,-5439393586742557),(0,3451887337045562)] else (none)
end FifthStrict.CloudRoute.Crop.P2L971S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0002Block0005 : List (Ledger × CropRoute.Packet × Box) := [(P2L950S6O0.localLedger,P2L950S6O0.packet,P2L950S6O0.box),(P2L950S7O0.localLedger,P2L950S7O0.packet,P2L950S7O0.box),(P2L950S10O0.localLedger,P2L950S10O0.packet,P2L950S10O0.box),(P2L950S11O0.localLedger,P2L950S11O0.packet,P2L950S11O0.box),(P2L950S12O0.localLedger,P2L950S12O0.packet,P2L950S12O0.box),(P2L950S15O0.localLedger,P2L950S15O0.packet,P2L950S15O0.box),(P2L950S16O0.localLedger,P2L950S16O0.packet,P2L950S16O0.box),(P2L950S17O0.localLedger,P2L950S17O0.packet,P2L950S17O0.box),(P2L950S18O0.localLedger,P2L950S18O0.packet,P2L950S18O0.box),(P2L950S19O0.localLedger,P2L950S19O0.packet,P2L950S19O0.box),(P2L950S20O0.localLedger,P2L950S20O0.packet,P2L950S20O0.box),(P2L959S0O0.localLedger,P2L959S0O0.packet,P2L959S0O0.box),(P2L959S1O0.localLedger,P2L959S1O0.packet,P2L959S1O0.box),(P2L959S2O0.localLedger,P2L959S2O0.packet,P2L959S2O0.box),(P2L959S3O0.localLedger,P2L959S3O0.packet,P2L959S3O0.box),(P2L971S0O0.localLedger,P2L971S0O0.packet,P2L971S0O0.box)]
private theorem batchOK_Part0002Block0005 : CropRoute.batchPackets batchRows_Part0002Block0005 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P2L950S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L950S6O0
namespace FifthStrict.CloudRoute.Crop.P2L950S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L950S7O0
namespace FifthStrict.CloudRoute.Crop.P2L950S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L950S10O0
namespace FifthStrict.CloudRoute.Crop.P2L950S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L950S11O0
namespace FifthStrict.CloudRoute.Crop.P2L950S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L950S12O0
namespace FifthStrict.CloudRoute.Crop.P2L950S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L950S15O0
namespace FifthStrict.CloudRoute.Crop.P2L950S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L950S16O0
namespace FifthStrict.CloudRoute.Crop.P2L950S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L950S17O0
namespace FifthStrict.CloudRoute.Crop.P2L950S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L950S18O0
namespace FifthStrict.CloudRoute.Crop.P2L950S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L950S19O0
namespace FifthStrict.CloudRoute.Crop.P2L950S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L950S20O0
namespace FifthStrict.CloudRoute.Crop.P2L959S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L959S0O0
namespace FifthStrict.CloudRoute.Crop.P2L959S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L959S1O0
namespace FifthStrict.CloudRoute.Crop.P2L959S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L959S2O0
namespace FifthStrict.CloudRoute.Crop.P2L959S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L959S3O0
namespace FifthStrict.CloudRoute.Crop.P2L971S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0002Block0005 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0002Block0005 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P2L971S0O0
