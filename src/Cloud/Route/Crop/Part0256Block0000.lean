import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L14S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(141484755040568805,169781706048682566),(28296951008113761,56593902016227522),(-27196967933712784,-24477271140341506),(-6458161865649292,-4305441243766195),(-43515148693940453,-32636361520455340),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,7,8,1,4,0] [6,0,0],.corner [1,72057594037927936,5,7,9,1,11,4,0] [0],.corner [1,72057594037927936,4,7,8,1,4,0] [0]],[0,1,-3,42445426512170641,2,-2,155633230544625685]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L14S0O0
namespace FifthStrict.CloudRoute.Crop.P256L14S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-43515148693940453,-21757574346970227),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,44853819770395904,4,2,1,4,0,0,5604630074170880,4,2,3,1,4,0,21599144193361152,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,5,2,3,1,4,0,0] [0],.corner [3,46819571227718400,4,2,1,4,0,0,5988833046454784,4,2,3,1,4,0,19249189763754752,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,4,9,1,11,4,0] [0]],[0,1,2,-1,14148475504056880,-5,-6458161865649292,3,-3,42445426512170641,0,1,2,-1,14148475504056880,-5,-6458161865649292,3,-3,42445426512170641,-2,155633230544625685]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L14S1O0
namespace FifthStrict.CloudRoute.Crop.P256L14S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,8,5,1,4,0] [0],.land 256 14 2 0],[0,1,-7,-10585628057901208]⟩
def localLedger : Ledger := fun key => if key = (256,14,2,0) then some [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-10585628057901208,0),(-21757574346970227,0),(-17221764975064777,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L14S2O0
namespace FifthStrict.CloudRoute.Crop.P256L14S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,44853819770395904,4,2,1,4,0,0,5604630074170880,4,2,3,1,4,0,21599144193361152,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,5,2,3,1,4,0,0] [0],.corner [3,46819571227718400,4,2,1,4,0,0,5988833046454784,4,2,3,1,4,0,19249189763754752,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,5,2,5,1,4,0,0] [0]],[0,1,2,-1,14148475504056880,-5,-6458161865649292,0,3,-5,-6458161865649292,-3,14148475504056880,0,1,2,-1,14148475504056880,-5,-6458161865649292,0,1,2,-1,14148475504056880,-5,-6458161865649292,-3,14148475504056880,-2,127336279536511924]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L14S3O0
namespace FifthStrict.CloudRoute.Crop.P256L14S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,8,5,1,4,0] [0],.corner [1,72057594037927936,4,9,1,4,0,0] [0],.land 256 14 4 0],[0,1,2,-9,-15056441479984447,-7,-10585546632819945]⟩
def localLedger : Ledger := fun key => if key = (256,14,4,0) then some [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-10585546632819945,0),(-21757574346970227,0),(-15056441479984447,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L14S4O0
namespace FifthStrict.CloudRoute.Crop.P256L14S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,44853819770395904,4,2,1,4,0,0,5604630074170880,4,2,3,1,4,0,21599144193361152,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,5,2,5,1,4,0,0] [0],.corner [1,72057594037927936,5,9,1,11,4,0,0] [0],.corner [1,72057594037927936,5,2,3,1,4,0,0] [0],.corner [3,46819571227718400,4,2,1,4,0,0,5988833046454784,4,2,3,1,4,0,19249189763754752,5,2,3,1,4,0,0] [0]],[0,1,-5,-6458161865649292,2,-3,42445426512170641,0,3,4,-1,14148475504056880,-5,-6458161865649292,2,-3,42445426512170641,-2,127336279536511924]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L14S5O0
namespace FifthStrict.CloudRoute.Crop.P256L14S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,8,1,4,0,0] [0],.land 256 14 6 0],[0,1,-7,-8108091978221462]⟩
def localLedger : Ledger := fun key => if key = (256,14,6,0) then some [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-8108091978221462,0),(-21757574346970227,0),(-17221764975064777,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L14S6O0
namespace FifthStrict.CloudRoute.Crop.P256L14S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,44853819770395904,4,2,1,4,0,0,5604630074170880,4,2,3,1,4,0,21599144193361152,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,5,2,3,1,4,0,0] [0],.corner [3,46819571227718400,4,2,1,4,0,0,5988833046454784,4,2,3,1,4,0,19249189763754752,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,5,2,8,1,4,0,0] [0]],[0,1,2,-1,14148475504056880,-5,-6458161865649292,0,1,2,-1,14148475504056880,-5,-6458161865649292,-3,14148475504056880,0,1,2,-1,14148475504056880,-5,-6458161865649292,0,3,-5,-6458161865649292,-3,14148475504056880,-2,155633230544625685]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L14S7O0
namespace FifthStrict.CloudRoute.Crop.P256L14S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,44853819770395904,4,2,1,4,0,0,5604630074170880,4,2,3,1,4,0,21599144193361152,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,5,2,3,1,4,0,0] [0],.corner [3,46819571227718400,4,2,1,4,0,0,5988833046454784,4,2,3,1,4,0,19249189763754752,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,5,9,1,11,4,0,0] [0]],[0,1,2,-1,14148475504056880,-5,-6458161865649292,3,-3,42445426512170641,0,1,2,-1,14148475504056880,-5,-6458161865649292,3,-3,42445426512170641,-2,155633230544625685]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L14S8O0
namespace FifthStrict.CloudRoute.Crop.P256L14S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,44853819770395904,4,2,1,4,0,0,5604630074170880,4,2,3,1,4,0,21599144193361152,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,5,2,3,1,4,0,0] [0],.corner [3,46819571227718400,4,2,1,4,0,0,5988833046454784,4,2,3,1,4,0,19249189763754752,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,5,9,1,11,4,0,0] [0],.corner [1,72057594037927936,5,2,8,1,4,0,0] [0]],[0,1,2,-1,14148475504056880,-5,-6458161865649292,3,-3,42445426512170641,0,4,-5,-6458161865649292,3,-3,42445426512170641,-2,155633230544625685]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L14S9O0
namespace FifthStrict.CloudRoute.Crop.P256L185S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,4,7,1,3,0] [0],.land 256 185 1 0],[0,1,-9,-4290068476654143]⟩
def localLedger : Ledger := fun key => if key = (256,185,1,0) then some [(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-5439393586742557,0),(-4290068476654143,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L185S1O0
namespace FifthStrict.CloudRoute.Crop.P256L345S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,8,5,1,0] [0],.land 256 345 0 0],[0,1,-7,-15496197447182875]⟩
def localLedger : Ledger := fun key => if key = (256,345,0,0) then some [(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15496197447182875,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L345S0O0
namespace FifthStrict.CloudRoute.Crop.P256L345S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,8,5,10,1,0] [0],.land 256 345 1 0],[0,1,-7,-15442123266888992]⟩
def localLedger : Ledger := fun key => if key = (256,345,1,0) then some [(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15442123266888992,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L345S1O0
namespace FifthStrict.CloudRoute.Crop.P256L345S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 256 345 2 0,.corner [1,72057594037927936,7,4,9,8,2,10,1,6,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,-9447618872380509]⟩
def localLedger : Ledger := fun key => if key = (256,345,2,0) then some [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9447618872380509),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L345S2O0
namespace FifthStrict.CloudRoute.Crop.P256L345S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,2,10,1,6,1,5,0] [0],.land 256 345 3 0],[0,1,0,-7,-10325406468552038,-5,-10293313457319426]⟩
def localLedger : Ledger := fun key => if key = (256,345,3,0) then some [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10293313457319426,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-10325406468552038),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L345S3O0
namespace FifthStrict.CloudRoute.Crop.P256L654S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,56284002312426752,4,4,9,2,1,0,15773591725501184,5,4,9,2,1,12,0] [0],.corner [1,72057594037927936,5,4,8,5,1,12,0] [0],.land 256 654 0 0,.corner [1,72057594037927936,6,4,8,2,5,1,12,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,4,2,5,1,6,12,2,1,4,1,1,5,1,0,0] [0]],[0,1,2,3,-9,-2160494915703849,4,-7,-13450903889371221,-7,-15476176965255377,-5,-11154246782245484]⟩
def localLedger : Ledger := fun key => if key = (256,654,0,0) then some [(73100456770960552,75458536021636699),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11154246782245484,-10763603109415486),(-19037877553598949,-16318180760227671),(-15476176965255377,-13450903889371221),(-8839014578456656,-8159090380113836),(-4305441243766195,-2160494915703849)] else (none)
end FifthStrict.CloudRoute.Crop.P256L654S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P256L14S0O0.localLedger,P256L14S0O0.packet,P256L14S0O0.box),(P256L14S1O0.localLedger,P256L14S1O0.packet,P256L14S1O0.box),(P256L14S2O0.localLedger,P256L14S2O0.packet,P256L14S2O0.box),(P256L14S3O0.localLedger,P256L14S3O0.packet,P256L14S3O0.box),(P256L14S4O0.localLedger,P256L14S4O0.packet,P256L14S4O0.box),(P256L14S5O0.localLedger,P256L14S5O0.packet,P256L14S5O0.box),(P256L14S6O0.localLedger,P256L14S6O0.packet,P256L14S6O0.box),(P256L14S7O0.localLedger,P256L14S7O0.packet,P256L14S7O0.box),(P256L14S8O0.localLedger,P256L14S8O0.packet,P256L14S8O0.box),(P256L14S9O0.localLedger,P256L14S9O0.packet,P256L14S9O0.box),(P256L185S1O0.localLedger,P256L185S1O0.packet,P256L185S1O0.box),(P256L345S0O0.localLedger,P256L345S0O0.packet,P256L345S0O0.box),(P256L345S1O0.localLedger,P256L345S1O0.packet,P256L345S1O0.box),(P256L345S2O0.localLedger,P256L345S2O0.packet,P256L345S2O0.box),(P256L345S3O0.localLedger,P256L345S3O0.packet,P256L345S3O0.box),(P256L654S0O0.localLedger,P256L654S0O0.packet,P256L654S0O0.box)]
private theorem batchOK_Part0256Block0000 : CropRoute.batchPackets batchRows_Part0256Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L14S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L14S0O0
namespace FifthStrict.CloudRoute.Crop.P256L14S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L14S1O0
namespace FifthStrict.CloudRoute.Crop.P256L14S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L14S2O0
namespace FifthStrict.CloudRoute.Crop.P256L14S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L14S3O0
namespace FifthStrict.CloudRoute.Crop.P256L14S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L14S4O0
namespace FifthStrict.CloudRoute.Crop.P256L14S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L14S5O0
namespace FifthStrict.CloudRoute.Crop.P256L14S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L14S6O0
namespace FifthStrict.CloudRoute.Crop.P256L14S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L14S7O0
namespace FifthStrict.CloudRoute.Crop.P256L14S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L14S8O0
namespace FifthStrict.CloudRoute.Crop.P256L14S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L14S9O0
namespace FifthStrict.CloudRoute.Crop.P256L185S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L185S1O0
namespace FifthStrict.CloudRoute.Crop.P256L345S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L345S0O0
namespace FifthStrict.CloudRoute.Crop.P256L345S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L345S1O0
namespace FifthStrict.CloudRoute.Crop.P256L345S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L345S2O0
namespace FifthStrict.CloudRoute.Crop.P256L345S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L345S3O0
namespace FifthStrict.CloudRoute.Crop.P256L654S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L654S0O0
