import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P131L1449S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(218417090593878093,219301370312881648),(-27196967933712784,-21757574346970227),(-538180155470775,0),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(4305441243766194,4843621399236968)]
def packet : CropRoute.Packet := ⟨#[.corner [4,39898185846044928,5,11,0,2,1,10,0,7220680128447744,5,4,5,6,1,10,0,10328359433862912,5,4,8,5,1,10,0,14610368629572352,5,4,8,5,6,1,0] [0],.corner [1,72057594037927936,5,4,8,5,1,10,0] [0]],[0,1,-2,24759832132099540]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1449S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1463S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-27196967933712784,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,5,2,1,10,0] [0],.corner [1,72057594037927936,4,4,5,1,10,0] [6,0,1,0,0],.corner [1,72057594037927936,5,4,5,2,1,7,0] [0]],[0,1,2,-7,-4305441243766195,-2,21222713256085320]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1463S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1463S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,6,8,5,2,1,10,4,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,8,5,1,10,4,0] [0],.land 131 1463 1 0,.corner [1,72057594037927936,5,8,5,2,1,7,0] [0]],[0,1,2,3,0,-9,6034257127987327,4,-7,-1423161981831049,-7,-4021259783823474,-6,-28666062308287370,-5,-1187182728844061]⟩
def localLedger : Ledger := fun key => if key = (131,1463,1,0) then some [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-1187182728844061,0),(-28666062308287370,-21757574346970227),(-4021259783823474,-1423161981831049),(-8159090380113836,-5439393586742557),(4305441243766194,6034257127987327)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1463S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1481S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(42445426512170641,56593902016227522),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,8,2,1,10,4,0] [0],.corner [1,72057594037927936,7,8,5,2,12,1,10,4,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,6,8,5,12,1,10,4,2,0,3,1,1,5,1,0,0] [6,0,0]],[0,1,2,2,2,2,2,3,-8,-3399620991714099,2,-1,68384298269608258,-8,-4079545190056918,-5,-538180155470775,2,-1,70742377520284405,-3,217532810874874538,-5,-1076360310941549,-6,-27196967933712784,-2,49519664264199081]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1481S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1510S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,5,6,1,10,0] [0],.land 131 1510 0 0],[0,1,-7,-5533181589414503]⟩
def localLedger : Ledger := fun key => if key = (131,1510,0,0) then some [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-5533181589414503,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1510S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1510S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,7,4,0,2,5,6,1,10,2,0,4,1,1,0,1,0,0] [0],.land 131 1510 1 0,.corner [1,72057594037927936,6,4,0,2,1,7,10,2,0,3,1,1,0,1,0,0] [0]],[0,1,2,0,-9,6204013290325639,3,-7,-1211655649507162,-7,-6108117603028084,-5,-1391521492288996]⟩
def localLedger : Ledger := fun key => if key = (131,1510,1,0) then some [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-1391521492288996,0),(-21757574346970227,-10878787173485114),(-6108117603028084,-1211655649507162),(-8159090380113836,-5439393586742557),(4305441243766194,6204013290325639)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1510S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1535S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,5,2,1,10,0] [5,0,6,0,0],.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,5,4,0,2,1,10,0] [0],.corner [2,47546286318435072,5,11,0,2,1,10,0,24511307719492864,5,4,5,2,1,10,0] [10,5,0,12,0,0,0]],[0,1,1,1,2,-5,-538180155470775,1,-1,70742377520284405,-3,217532810874874538,-5,-1076360310941549,-6,-16318180760227671,1,1,1,1,3,-8,-4079545190056918,-5,-538180155470775,1,-1,70742377520284405,-3,217532810874874538,-5,-1076360310941549,1,1,1,2,-5,-538180155470775,1,-1,70742377520284405,-3,217532810874874538,-5,-1076360310941549,-6,-16318180760227671,-2,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1535S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1535S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,2,1,10,0] [0],.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [2,60687223028210688,5,11,0,2,1,10,0,11370371009717248,5,4,2,12,1,10,0] [0],.corner [1,72057594037927936,6,4,2,6,1,7,10,2,1,4,1,1,6,1,0,0] [0],.corner [2,60878202352011264,5,11,0,2,1,10,0,11179391685916672,5,4,2,12,1,10,0] [0]],[0,1,2,1,-9,5381801554707742,3,-6,-16318180760227671,-3,215764251436867428,1,-9,6458161865649291,-4,-27196967933712784,0,4,1,-9,6458161865649291,-4,-27196967933712784,-2,21222713256085320]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1535S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1535S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,2,1,10,0] [0],.corner [1,72057594037927936,5,4,5,1,7,10,0] [0],.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,5,4,2,5,1,10,0] [0]],[0,1,2,-9,6458161865649291,-4,-27196967933712784,3,1,2,-9,6458161865649291,-4,-27196967933712784,-2,35371188760142201]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1535S2O0
namespace FifthStrict.CloudRoute.Crop.P131L1535S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(42445426512170641,56593902016227522),(212227132560853208,219301370312881648),(-32636361520455340,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,2,5,1,10,0] [0],.corner [1,72057594037927936,5,4,5,1,7,10,0] [0],.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,5,4,2,5,1,7,0] [0]],[0,1,2,-9,6458161865649291,-4,-27196967933712784,0,3,2,-9,6458161865649291,-4,-27196967933712784,-2,49519664264199081]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1535S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1720S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1614540466412324,-1076360310941549),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,4,5,6,1,10,0] [0],.corner [1,72057594037927936,7,4,2,5,6,1,9,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,4,11,2,5,6,1,9,10,2,0,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,5,4,2,1,9,10,0] [0],.corner [1,72057594037927936,4,4,2,1,10,0] [0],.corner [1,72057594037927936,5,4,11,2,1,9,0] [0],.corner [3,44958562452087040,5,4,5,1,9,10,0,17906843399196672,5,4,2,5,1,10,0,9192188186644224,5,4,2,5,1,9,0] [0]],[0,1,2,3,-4,-25837119537027145,-3,221069929750888758,4,-8,-6799241983428197,-1,58362461454234633,0,5,2,6,-4,-25837119537027145,-3,221069929750888758,4,-8,-6799241983428197,-1,58362461454234633,-2,22991272694092430,7,-2,24759832132099540]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1720S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1720S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,0,5,6,1,9,10,4,2,1,5,1,1,5,1,0,0] [0],.land 131 1720 1 0,.corner [1,72057594037927936,8,11,0,2,5,1,9,10,4,2,0,4,1,1,0,1,0,0] [0]],[0,1,2,-9,6105475971630653,-7,-5943381693266394]⟩
def localLedger : Ledger := fun key => if key = (131,1720,1,0) then some [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-5943381693266394,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6105475971630653)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1720S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1720S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,2,1,9,7,10,1,1,0] [0],.land 131 1720 2 0,.corner [1,72057594037927936,6,4,2,6,1,9,10,0] [0],.corner [1,72057594037927936,7,4,2,6,1,9,7,10,2,1,5,1,1,6,1,0,0] [0]],[0,1,2,-9,5708674256814175,0,-7,-3071178965281513,3,-6,-16993335916781081,-5,-1633550700871409]⟩
def localLedger : Ledger := fun key => if key = (131,1720,2,0) then some [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1633550700871409,-1076360310941549),(-21757574346970227,-16993335916781081),(-4305441243766195,-3071178965281513),(-8159090380113836,-5439393586742557),(4305441243766194,5708674256814175)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1720S2O0
namespace FifthStrict.CloudRoute.Crop.P131L1720S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 131 1720 3 0,.corner [1,72057594037927936,8,11,0,5,2,1,9,10,4,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,8,11,0,2,1,9,7,10,4,2,1,5,1,1,2,1,0,0] [0]],[0,1,-9,6105475971630653,2,-7,-2699833757286753]⟩
def localLedger : Ledger := fun key => if key = (131,1720,3,0) then some [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,-2699833757286753),(-8159090380113836,-5439393586742557),(4305441243766194,6105475971630653)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1720S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,2,5,6,1,9,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,4,2,5,1,9,10,1,1,0] [0]],[0,1,-2,24759832132099540]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1724S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,5,6,1,0] [0],.corner [1,72057594037927936,3,4,5,1,0] [0],.corner [1,72057594037927936,4,4,2,5,1,0] [0]],[0,1,-2,22991272694092430,2,-2,24759832132099540]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1724S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0131Block0003 : List (Ledger × CropRoute.Packet × Box) := [(P131L1449S0O0.localLedger,P131L1449S0O0.packet,P131L1449S0O0.box),(P131L1463S0O0.localLedger,P131L1463S0O0.packet,P131L1463S0O0.box),(P131L1463S1O0.localLedger,P131L1463S1O0.packet,P131L1463S1O0.box),(P131L1481S0O0.localLedger,P131L1481S0O0.packet,P131L1481S0O0.box),(P131L1510S0O0.localLedger,P131L1510S0O0.packet,P131L1510S0O0.box),(P131L1510S1O0.localLedger,P131L1510S1O0.packet,P131L1510S1O0.box),(P131L1535S0O0.localLedger,P131L1535S0O0.packet,P131L1535S0O0.box),(P131L1535S1O0.localLedger,P131L1535S1O0.packet,P131L1535S1O0.box),(P131L1535S2O0.localLedger,P131L1535S2O0.packet,P131L1535S2O0.box),(P131L1535S3O0.localLedger,P131L1535S3O0.packet,P131L1535S3O0.box),(P131L1720S0O0.localLedger,P131L1720S0O0.packet,P131L1720S0O0.box),(P131L1720S1O0.localLedger,P131L1720S1O0.packet,P131L1720S1O0.box),(P131L1720S2O0.localLedger,P131L1720S2O0.packet,P131L1720S2O0.box),(P131L1720S3O0.localLedger,P131L1720S3O0.packet,P131L1720S3O0.box),(P131L1724S0O0.localLedger,P131L1724S0O0.packet,P131L1724S0O0.box),(P131L1724S1O0.localLedger,P131L1724S1O0.packet,P131L1724S1O0.box)]
private theorem batchOK_Part0131Block0003 : CropRoute.batchPackets batchRows_Part0131Block0003 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P131L1449S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1449S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1463S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1463S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1463S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1463S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1481S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1481S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1510S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1510S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1510S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1510S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1535S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1535S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1535S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1535S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1535S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1535S2O0
namespace FifthStrict.CloudRoute.Crop.P131L1535S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1535S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1720S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1720S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1720S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1720S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1720S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1720S2O0
namespace FifthStrict.CloudRoute.Crop.P131L1720S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1720S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1724S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0003 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0003 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1724S1O0
