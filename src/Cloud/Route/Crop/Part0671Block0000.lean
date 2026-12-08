import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P671L316S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(191004419304767886,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(14530864197710904,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,12,1,10,4,0] [0],.corner [1,72057594037927936,5,2,12,1,5,4,0] [0],.land 671 316 0 0,.corner [1,72057594037927936,5,2,7,12,1,10,0] [0],.corner [1,72057594037927936,5,2,7,12,1,5,0] [0],.corner [1,72057594037927936,5,2,1,5,10,4,0] [0],.corner [1,72057594037927936,5,2,0,7,1,5,0] [0]],[0,1,2,3,-9,16510096794460466,-9,13390898648512077,4,5,-1,4716158501352293,-6,-11998366188178730,6,-5,12532260357956129,-4,-24582278870693127]⟩
def localLedger : Ledger := fun key => if key = (671,316,0,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-16318180760227671,-11998366188178730),(14530864197710904,15069044353181679),(0,5439393586742556),(13390898648512077,16510096794460466)] else (none)
end FifthStrict.CloudRoute.Crop.P671L316S0O0
namespace FifthStrict.CloudRoute.Crop.P671L322S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(15607224508652453,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,12,1,10,5,0] [0],.corner [1,72057594037927936,6,2,12,1,10,5,6,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,2,7,12,1,10,5,6,2,1,4,1,1,12,1,0,0] [0],.corner [1,72057594037927936,7,2,12,1,9,10,5,6,2,1,3,1,1,1,1,0,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,2,12,1,10,5,11,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,2,12,1,9,5,0] [0]],[0,1,2,-9,15069044353181679,1,-1,2358079250676146,3,-8,2719696793371278,4,5,-8,2719696793371278,-6,-19037877553598949,-3,194541538180782106,1,1,4,5,-8,2719696793371278,-6,-19037877553598949,-3,194541538180782106,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P671L322S0O0
namespace FifthStrict.CloudRoute.Crop.P671L322S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(15069044353181679,15607224508652453),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,12,1,10,5,0] [0],.corner [1,72057594037927936,5,2,7,12,1,5,0] [0],.corner [1,72057594037927936,6,2,12,1,10,5,6,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,2,12,1,10,5,11,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,2,12,1,9,5,0] [0]],[0,1,-3,194541538180782106,2,2,3,4,-8,2719696793371278,-6,-19037877553598949,-3,194541538180782106,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P671L322S1O0
namespace FifthStrict.CloudRoute.Crop.P671L322S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,12,1,10,5,4,6,2,2,5,1,1,10,1,0,0] [0],.land 671 322 2 0,.corner [1,72057594037927936,5,2,1,10,5,4,0] [0]],[0,1,2,-9,17135560313589383,-5,9319078212680011]⟩
def localLedger : Ledger := fun key => if key = (671,322,2,0) then some [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(9319078212680011,12916323731298582),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17135560313589383)] else (none)
end FifthStrict.CloudRoute.Crop.P671L322S2O0
namespace FifthStrict.CloudRoute.Crop.P671L322S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,0,12,1,10,4,2,0,3,1,1,0,1,0,0] [0],.corner [2,38770857792656384,5,2,0,1,10,4,0,33286736245271552,5,2,0,12,1,4,0] [0]],[0,1,-3,191004419304767886]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P671L322S3O0
namespace FifthStrict.CloudRoute.Crop.P671L322S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.land 671 322 4 0,.corner [1,72057594037927936,5,2,0,1,10,4,0] [0],.corner [1,72057594037927936,6,2,0,12,1,10,4,2,1,4,1,1,12,1,0,0] [0]],[0,1,-9,16767190363652449,2,-5,15223795242137534]⟩
def localLedger : Ledger := fun key => if key = (671,322,4,0) then some [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,15223795242137534),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,16767190363652449)] else (none)
end FifthStrict.CloudRoute.Crop.P671L322S4O0
namespace FifthStrict.CloudRoute.Crop.P671L322S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,12,1,10,4,0] [0],.corner [1,72057594037927936,5,2,12,1,5,4,0] [0],.land 671 322 5 0,.corner [1,72057594037927936,6,2,12,1,10,5,4,2,0,2,1,1,12,1,0,0] [0],.corner [1,72057594037927936,4,2,12,1,5,0] [10,0,2,0,1,0,0],.corner [1,72057594037927936,4,0,7,1,5,0] [0],.corner [1,72057594037927936,6,2,12,1,5,4,11,2,2,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,2,12,1,5,11,0] [0],.corner [1,72057594037927936,7,2,0,12,1,5,4,11,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,2,0,12,1,5,4,11,2,3,6,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,2,12,1,9,5,0] [0],.corner [2,57009846490743040,5,2,1,5,4,11,0,15047747547184896,5,2,12,1,5,11,0] [0],.corner [1,72057594037927936,6,2,12,1,9,5,4,2,1,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,2,1,8,5,4,0] [0]],[0,1,2,-9,13759963954231477,3,4,5,6,7,8,-5,10763603109415485,-9,15069044353181679,6,7,9,-5,10763603109415485,-9,15069044353181679,-1,2358079250676146,7,-6,-13679770697538698,10,-8,2719696793371278,-2,308613621932240706,-3,194541538180782106,1,5,11,12,-8,2719696793371278,-2,308613621932240706,-3,194541538180782106,-1,4716158501352293,-3,191004419304767886,-7,15914215079411941,13,-6,-11041360634849724,-4,-25670645417953275]⟩
def localLedger : Ledger := fun key => if key = (671,322,5,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-25670645417953275,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-11041360634849724),(15069044353181679,15914215079411941),(0,5439393586742556),(13759963954231477,17221764975064777)] else (none)
end FifthStrict.CloudRoute.Crop.P671L322S5O0
namespace FifthStrict.CloudRoute.Crop.P671L328S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,16683584819594002),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,12,1,10,5,6,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,2,12,1,10,5,6,2,2,5,1,1,10,1,0,0] [2,0,12,0,0],.corner [1,72057594037927936,4,2,12,1,5,0] [0],.corner [1,72057594037927936,6,2,12,1,10,5,11,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,2,12,1,9,5,0] [0],.corner [1,72057594037927936,5,2,12,1,5,6,0] [0],.corner [1,72057594037927936,3,2,1,5,0] [0]],[0,1,2,3,-9,15069044353181679,2,3,-9,15069044353181679,-1,2358079250676146,4,-8,2719696793371278,-6,-19037877553598949,-3,194541538180782106,0,0,5,3,-9,15069044353181679,6,-1,7074237752028440,4,-8,2719696793371278,-6,-19037877553598949,-3,194541538180782106,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P671L328S0O0
namespace FifthStrict.CloudRoute.Crop.P671L328S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,0,12,1,10,4,2,0,3,1,1,0,1,0,0] [0],.corner [2,38770857792656384,5,2,0,1,10,4,0,33286736245271552,5,2,0,12,1,4,0] [0]],[0,1,-3,191004419304767886]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P671L328S1O0
namespace FifthStrict.CloudRoute.Crop.P671L328S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,0,12,1,10,0] [0],.corner [1,72057594037927936,6,2,0,12,1,10,4,2,1,4,1,1,12,1,0,0] [0],.corner [1,72057594037927936,3,2,1,4,0] [0]],[0,1,2,-1,14148475504056880,-3,191004419304767886]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P671L328S2O0
namespace FifthStrict.CloudRoute.Crop.P671L328S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,12,1,10,5,4,2,0,2,1,1,12,1,0,0] [0],.corner [1,72057594037927936,4,0,7,1,5,0] [0],.corner [1,72057594037927936,4,2,12,1,5,0] [10,0,0],.corner [1,72057594037927936,5,2,12,1,5,4,0] [0],.corner [1,72057594037927936,5,2,12,1,5,11,0] [0],.corner [1,72057594037927936,7,2,0,12,1,5,4,11,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,2,12,1,9,5,4,2,1,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,2,12,1,8,5,4,11,2,0,3,1,1,12,1,0,0] [0],.corner [1,72057594037927936,7,2,12,1,9,8,5,4,2,0,4,1,1,12,1,0,0] [0],.corner [1,72057594037927936,3,0,1,5,0] [0],.corner [1,72057594037927936,5,2,12,1,5,11,0] [10,0,2,0,12,0,0],.corner [1,72057594037927936,6,2,12,1,9,5,4,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,2,12,1,8,5,4,1,5,0] [0],.corner [1,72057594037927936,4,2,1,5,4,0] [0]],[0,1,2,3,4,4,5,-5,10763603109415485,-9,15069044353181679,6,-8,2719696793371278,7,8,-8,2719696793371278,-6,-13598483966856393,-4,-24477271140341506,-3,194541538180782106,9,-7,16683584819594002,-2,308613621932240706,1,3,3,10,11,-8,2719696793371278,12,-6,-13598483966856393,-4,-24477271140341506,-3,194541538180782106,13,-7,16683584819594002,-2,308613621932240706,-1,4716158501352293,-3,191004419304767886]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P671L328S3O0
namespace FifthStrict.CloudRoute.Crop.P671L351S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,16683584819594002),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,0,7,1,9,5,6,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,2,1,9,5,6,0] [0],.corner [1,72057594037927936,6,2,0,7,1,9,5,1,5,0] [0],.corner [1,72057594037927936,4,2,1,9,5,0] [2,0,10,12,1,0,0,0,0],.corner [1,72057594037927936,4,2,1,9,5,0] [0],.corner [1,72057594037927936,4,2,1,9,5,0] [2,0,10,0,0]],[0,1,-1,2358079250676146,1,-8,2719696793371278,2,3,-1,2358079250676146,4,-8,2719696793371278,-6,-19037877553598949,4,-3,208690013684838987,5,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P671L351S0O0
namespace FifthStrict.CloudRoute.Crop.P671L351S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,2,0,1,4,0] [2,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P671L351S1O0
namespace FifthStrict.CloudRoute.Crop.P671L351S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,0,12,1,5,0] [0],.corner [1,72057594037927936,5,2,0,12,9,5,0] [0]],[0,1,-3,205152894808824767]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P671L351S2O0
namespace FifthStrict.CloudRoute.Crop.P671L351S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,2,0,1,4,0] [2,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P671L351S3O0
namespace FifthStrict.CloudRoute.Crop.P671L351S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,12,1,9,4,0] [0],.corner [3,12744126506778112,5,2,1,9,5,4,0,210996066911744,5,2,0,1,9,4,0,59102471464238080,5,2,0,1,9,5,0] [0]],[0,1,-3,205152894808824767]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P671L351S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0671Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P671L316S0O0.localLedger,P671L316S0O0.packet,P671L316S0O0.box),(P671L322S0O0.localLedger,P671L322S0O0.packet,P671L322S0O0.box),(P671L322S1O0.localLedger,P671L322S1O0.packet,P671L322S1O0.box),(P671L322S2O0.localLedger,P671L322S2O0.packet,P671L322S2O0.box),(P671L322S3O0.localLedger,P671L322S3O0.packet,P671L322S3O0.box),(P671L322S4O0.localLedger,P671L322S4O0.packet,P671L322S4O0.box),(P671L322S5O0.localLedger,P671L322S5O0.packet,P671L322S5O0.box),(P671L328S0O0.localLedger,P671L328S0O0.packet,P671L328S0O0.box),(P671L328S1O0.localLedger,P671L328S1O0.packet,P671L328S1O0.box),(P671L328S2O0.localLedger,P671L328S2O0.packet,P671L328S2O0.box),(P671L328S3O0.localLedger,P671L328S3O0.packet,P671L328S3O0.box),(P671L351S0O0.localLedger,P671L351S0O0.packet,P671L351S0O0.box),(P671L351S1O0.localLedger,P671L351S1O0.packet,P671L351S1O0.box),(P671L351S2O0.localLedger,P671L351S2O0.packet,P671L351S2O0.box),(P671L351S3O0.localLedger,P671L351S3O0.packet,P671L351S3O0.box),(P671L351S4O0.localLedger,P671L351S4O0.packet,P671L351S4O0.box)]
private theorem batchOK_Part0671Block0000 : CropRoute.batchPackets batchRows_Part0671Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P671L316S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L316S0O0
namespace FifthStrict.CloudRoute.Crop.P671L322S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L322S0O0
namespace FifthStrict.CloudRoute.Crop.P671L322S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L322S1O0
namespace FifthStrict.CloudRoute.Crop.P671L322S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L322S2O0
namespace FifthStrict.CloudRoute.Crop.P671L322S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L322S3O0
namespace FifthStrict.CloudRoute.Crop.P671L322S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L322S4O0
namespace FifthStrict.CloudRoute.Crop.P671L322S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L322S5O0
namespace FifthStrict.CloudRoute.Crop.P671L328S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L328S0O0
namespace FifthStrict.CloudRoute.Crop.P671L328S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L328S1O0
namespace FifthStrict.CloudRoute.Crop.P671L328S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L328S2O0
namespace FifthStrict.CloudRoute.Crop.P671L328S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L328S3O0
namespace FifthStrict.CloudRoute.Crop.P671L351S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L351S0O0
namespace FifthStrict.CloudRoute.Crop.P671L351S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L351S1O0
namespace FifthStrict.CloudRoute.Crop.P671L351S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L351S2O0
namespace FifthStrict.CloudRoute.Crop.P671L351S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L351S3O0
namespace FifthStrict.CloudRoute.Crop.P671L351S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0671Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0671Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P671L351S4O0
