import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L5812S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,9141425765598208,6,0,2,10,1,11,4,2,2,4,1,1,1,1,0,0,2517891644286208,5,0,1,11,4,12,0,46073337952603904,7,12,9,2,10,1,11,4,2,0,5,1,1,9,1,2,3,5,1,1,1,1,0,0,0,14324938675439616,6,2,1,11,4,12,0,2,1,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,6,2,1,11,4,12,0,0] [0]],[0,1,-4,-5439393586742557,0,1,-4,-5439393586742557,-2,304192223337222931]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L5812S3O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 5812 4 0,.corner [1,72057594037927936,7,0,7,1,11,4,12,9,2,0,3,1,1,7,1,0,0] [0]],[0,1,-5,16464438220574274]⟩
def localLedger : Ledger := fun key => if key = (527,5812,4,0) then some [(9432317002704587,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,16464438220574274),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5812S4O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 5812 5 0,.corner [1,72057594037927936,6,0,2,1,11,8,5,0] [0]],[0,1,-7,16223651284913074]⟩
def localLedger : Ledger := fun key => if key = (527,5812,5,0) then some [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16223651284913074),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5812S5O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,9141425765598208,6,0,2,10,1,11,4,2,2,4,1,1,1,1,0,0,2517891644286208,5,0,1,11,4,12,0,46073337952603904,7,12,9,2,10,1,11,4,2,0,5,1,1,9,1,2,3,5,1,1,1,1,0,0,0,14324938675439616,6,2,1,11,4,12,0,2,1,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,6,0,2,1,11,4,5,0] [0],.corner [1,72057594037927936,5,0,2,1,4,5,0] [0]],[0,1,-4,-5439393586742557,2,-2,332489174345336692]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L5812S6O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,9141425765598208,6,0,2,10,1,11,4,2,2,4,1,1,1,1,0,0,2517891644286208,5,0,1,11,4,12,0,46073337952603904,7,12,9,2,10,1,11,4,2,0,5,1,1,9,1,2,3,5,1,1,1,1,0,0,0,14324938675439616,6,2,1,11,4,12,0,2,1,4,1,1,11,1,0,0] [4,0,0],.corner [1,72057594037927936,5,0,7,1,4,5,0] [0],.corner [4,9141425765598208,6,0,2,10,1,11,4,2,2,4,1,1,1,1,0,0,2517891644286208,5,0,1,11,4,12,0,46073337952603904,7,12,9,2,10,1,11,4,2,0,5,1,1,9,1,2,3,5,1,1,1,1,0,0,0,14324938675439616,6,2,1,11,4,12,0,2,1,4,1,1,11,1,0,0] [0],.corner [3,23360587086685696,5,0,1,11,4,5,0,37026922021288192,5,0,7,1,4,5,0,11670084929954048,3,0,1,5,0] [2,0,0],.corner [2,41800464704339968,5,0,1,11,4,5,0,30257129333587968,5,0,7,1,4,5,0] [2,0,0]],[0,1,2,2,3,-3,5305678314021330,-3,3537118876014220,2,-9,5381801554707742,2,-1,11790396253380733,-6,-16318180760227671,2,-9,6458161865649291,2,-1,14148475504056880,-4,-5439393586742557,0,1,2,4,-3,3537118876014220,2,-9,5381801554707742,2,-1,11790396253380733,-6,-16318180760227671,2,-9,6458161865649291,2,-1,14148475504056880,-4,-5439393586742557,-2,318340698841279812]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L5812S7O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,9141425765598208,6,0,2,10,1,11,4,2,2,4,1,1,1,1,0,0,2517891644286208,5,0,1,11,4,12,0,46073337952603904,7,12,9,2,10,1,11,4,2,0,5,1,1,9,1,2,3,5,1,1,1,1,0,0,0,14324938675439616,6,2,1,11,4,12,0,2,1,4,1,1,11,1,0,0] [4,0,0],.corner [1,72057594037927936,5,0,7,1,4,5,0] [0],.corner [4,9141425765598208,6,0,2,10,1,11,4,2,2,4,1,1,1,1,0,0,2517891644286208,5,0,1,11,4,12,0,46073337952603904,7,12,9,2,10,1,11,4,2,0,5,1,1,9,1,2,3,5,1,1,1,1,0,0,0,14324938675439616,6,2,1,11,4,12,0,2,1,4,1,1,11,1,0,0] [0],.corner [2,41800464704339968,5,0,1,11,4,5,0,30257129333587968,5,0,7,1,4,5,0] [2,0,0],.corner [1,72057594037927936,5,0,2,1,4,5,0] [0]],[0,1,2,3,-3,3537118876014220,2,-9,5381801554707742,2,-1,11790396253380733,-6,-16318180760227671,2,-9,6458161865649291,2,-1,14148475504056880,-4,-5439393586742557,0,4,-4,-5439393586742557,-2,332489174345336692]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L5812S8O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,9141425765598208,6,0,2,10,1,11,4,2,2,4,1,1,1,1,0,0,2517891644286208,5,0,1,11,4,12,0,46073337952603904,7,12,9,2,10,1,11,4,2,0,5,1,1,9,1,2,3,5,1,1,1,1,0,0,0,14324938675439616,6,2,1,11,4,12,0,2,1,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,9,0,2,7,1,11,4,5,12,9,2,0,4,1,1,2,1,0,2,0,3,1,1,4,1,0,0] [0],.corner [1,72057594037927936,9,0,2,7,1,11,4,5,12,9,2,0,4,1,1,2,1,0,2,0,4,1,1,4,1,0,0] [0]],[0,1,-4,-5439393586742557,0,2,-4,-5439393586742557,-2,332489174345336692]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L5812S9O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 5812 10 0,.corner [1,72057594037927936,8,0,2,1,11,8,5,12,9,2,2,6,1,1,11,1,0,0] [0]],[0,1,-7,17173454681717989]⟩
def localLedger : Ledger := fun key => if key = (527,5812,10,0) then some [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17173454681717989),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5812S10O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,1,11,4,12,9,2,0,3,1,1,7,1,0,0] [0],.corner [4,9141425765598208,6,0,2,10,1,11,4,2,2,4,1,1,1,1,0,0,2517891644286208,5,0,1,11,4,12,0,46073337952603904,7,12,9,2,10,1,11,4,2,0,5,1,1,9,1,2,3,5,1,1,1,1,0,0,0,14324938675439616,6,2,1,11,4,12,0,2,1,4,1,1,11,1,0,0] [4,0,0]],[0,1,0,-4,-5439393586742557,-2,332489174345336692]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L5812S12O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 5812 13 0,.corner [1,72057594037927936,5,0,1,11,4,12,0] [0]],[0,1,-5,16464438220574274]⟩
def localLedger : Ledger := fun key => if key = (527,5812,13,0) then some [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,16464438220574274),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5812S13O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,2,7,1,11,8,4,5,12,9,2,2,7,1,1,11,1,2,2,5,1,1,4,1,0,0,0] [10,2,0,0,0],.corner [4,9141425765598208,6,0,2,10,1,11,4,2,2,4,1,1,1,1,0,0,2517891644286208,5,0,1,11,4,12,0,46073337952603904,7,12,9,2,10,1,11,4,2,0,5,1,1,9,1,2,3,5,1,1,1,1,0,0,0,14324938675439616,6,2,1,11,4,12,0,2,1,4,1,1,11,1,0,0] [4,0,0],.corner [1,72057594037927936,9,0,7,1,11,8,4,5,12,9,2,1,4,1,1,1,1,0,2,0,3,1,1,4,1,0,0] [2,10,6,0,9,0,5,12,8,0,0,0,0,0,0]],[0,1,2,-4,-5439393586742557,-2,332489174345336692]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L5812S14O0
namespace FifthStrict.CloudRoute.Crop.P527L5923S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-27196967933712784,-24477271140341506),(3767261088295419,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,2,7,1,0] [0],.land 527 5923 0 0,.corner [1,72057594037927936,5,4,9,2,1,5,0] [0]],[0,1,2,-7,2935722217705255,-7,408085213466878]⟩
def localLedger : Ledger := fun key => if key = (527,5923,0,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-27196967933712784,-24477271140341506),(3767261088295419,4305441243766194),(-21757574346970227,-16318180760227671),(408085213466878,2935722217705255),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5923S0O0
namespace FifthStrict.CloudRoute.Crop.P527L5923S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-27196967933712784,-24477271140341506),(3229080932824645,3767261088295419),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,2,7,1,0] [0],.land 527 5923 1 0,.corner [1,72057594037927936,5,4,9,2,1,5,0] [0],.corner [1,72057594037927936,7,4,9,2,7,1,11,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-7,2459897101235202,-7,9765965719960,3,-6,-16464052712446170]⟩
def localLedger : Ledger := fun key => if key = (527,5923,1,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-27196967933712784,-24477271140341506),(3229080932824645,3767261088295419),(-21757574346970227,-16464052712446170),(9765965719960,2459897101235202),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5923S1O0
namespace FifthStrict.CloudRoute.Crop.P527L5923S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 5923 2 0,.corner [1,72057594037927936,6,4,9,2,1,8,5,2,1,4,1,1,2,1,0,0] [0]],[0,1,-7,4140125990948440]⟩
def localLedger : Ledger := fun key => if key = (527,5923,2,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4140125990948440),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5923S2O0
namespace FifthStrict.CloudRoute.Crop.P527L5937S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 5937 0 0,.corner [1,72057594037927936,8,9,6,2,7,1,11,5,4,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,5,4,0] [0]],[0,1,-9,4248112942525560,2,-7,1430036996878209,2,-6,-16471433571803475]⟩
def localLedger : Ledger := fun key => if key = (527,5937,0,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-21757574346970227,-16471433571803475),(0,1430036996878209),(-8159090380113836,-5439393586742557),(0,4248112942525560)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5937S0O0
namespace FifthStrict.CloudRoute.Crop.P527L5937S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,62176879129343488,5,9,2,1,5,4,0,9880714908584448,5,9,2,1,11,4,0] [0],.corner [1,72057594037927936,5,9,6,2,1,4,0] [0],.land 527 5937 1 0,.corner [1,72057594037927936,8,9,6,2,7,1,11,5,4,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,5,4,0] [0]],[0,1,1,2,3,-9,3696259858586088,-8,-8055728445210040,4,-7,919954259050644,4,-6,-17919957665008054,-6,-21751589963785377,-5,1190248779470374]⟩
def localLedger : Ledger := fun key => if key = (527,5937,1,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(1190248779470374,1614540466412322),(-21751589963785377,-17919957665008054),(0,919954259050644),(-8055728445210040,-5439393586742557),(0,3696259858586088)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5937S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0062 : List (Ledger × CropRoute.Packet × Box) := [(P527L5812S3O0.localLedger,P527L5812S3O0.packet,P527L5812S3O0.box),(P527L5812S4O0.localLedger,P527L5812S4O0.packet,P527L5812S4O0.box),(P527L5812S5O0.localLedger,P527L5812S5O0.packet,P527L5812S5O0.box),(P527L5812S6O0.localLedger,P527L5812S6O0.packet,P527L5812S6O0.box),(P527L5812S7O0.localLedger,P527L5812S7O0.packet,P527L5812S7O0.box),(P527L5812S8O0.localLedger,P527L5812S8O0.packet,P527L5812S8O0.box),(P527L5812S9O0.localLedger,P527L5812S9O0.packet,P527L5812S9O0.box),(P527L5812S10O0.localLedger,P527L5812S10O0.packet,P527L5812S10O0.box),(P527L5812S12O0.localLedger,P527L5812S12O0.packet,P527L5812S12O0.box),(P527L5812S13O0.localLedger,P527L5812S13O0.packet,P527L5812S13O0.box),(P527L5812S14O0.localLedger,P527L5812S14O0.packet,P527L5812S14O0.box),(P527L5923S0O0.localLedger,P527L5923S0O0.packet,P527L5923S0O0.box),(P527L5923S1O0.localLedger,P527L5923S1O0.packet,P527L5923S1O0.box),(P527L5923S2O0.localLedger,P527L5923S2O0.packet,P527L5923S2O0.box),(P527L5937S0O0.localLedger,P527L5937S0O0.packet,P527L5937S0O0.box),(P527L5937S1O0.localLedger,P527L5937S1O0.packet,P527L5937S1O0.box)]
private theorem batchOK_Part0527Block0062 : CropRoute.batchPackets batchRows_Part0527Block0062 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L5812S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5812S3O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5812S4O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5812S5O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5812S6O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5812S7O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5812S8O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5812S9O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5812S10O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5812S12O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5812S13O0
namespace FifthStrict.CloudRoute.Crop.P527L5812S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5812S14O0
namespace FifthStrict.CloudRoute.Crop.P527L5923S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5923S0O0
namespace FifthStrict.CloudRoute.Crop.P527L5923S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5923S1O0
namespace FifthStrict.CloudRoute.Crop.P527L5923S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5923S2O0
namespace FifthStrict.CloudRoute.Crop.P527L5937S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5937S0O0
namespace FifthStrict.CloudRoute.Crop.P527L5937S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0062 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0062 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5937S1O0
