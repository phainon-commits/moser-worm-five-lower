import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P131L1724S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,4,5,6,1,10,0] [0],.corner [1,72057594037927936,7,4,2,5,6,1,9,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,4,11,2,5,6,1,9,10,2,0,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,5,4,2,1,9,10,0] [0],.corner [1,72057594037927936,6,4,5,6,1,9,10,2,1,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,4,4,5,1,10,0] [0],.corner [1,72057594037927936,5,4,11,2,1,9,0] [0],.corner [1,72057594037927936,5,4,11,2,1,10,0] [0],.corner [1,72057594037927936,5,4,2,5,1,10,0] [0],.corner [1,72057594037927936,5,4,11,5,1,9,0] [0],.corner [1,72057594037927936,5,4,5,1,9,10,0] [0],.corner [3,43836497189701888,5,4,5,1,9,10,0,18349817021003520,5,4,2,5,1,10,0,9871279827222528,5,4,2,5,1,9,0] [0]],[0,1,2,3,-4,-25837119537027145,4,-8,-6799241983428197,-3,221069929750888758,1,2,3,-4,-25837119537027145,5,-8,-6799241983428197,-3,221069929750888758,-5,-807270233206162,-1,58362461454234633,0,6,2,7,-4,-25837119537027145,4,-8,-6799241983428197,-3,221069929750888758,2,8,-4,-25837119537027145,9,-8,-6799241983428197,2,10,-4,-25837119537027145,11,-8,-6799241983428197,-3,221069929750888758,-5,-807270233206162,-1,58362461454234633,-2,22991272694092430,12,-2,24759832132099540]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1724S2O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,0,5,6,1,9,10,4,2,1,5,1,1,5,1,0,0] [0],.land 131 1724 3 0],[0,1,-7,-5823425975319575]⟩
def localLedger : Ledger := fun key => if key = (131,1724,3,0) then some [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-5823425975319575,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1724S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 131 1724 4 0,.corner [1,72057594037927936,5,4,2,1,7,10,0] [0]],[0,1,-7,-2080892891570150]⟩
def localLedger : Ledger := fun key => if key = (131,1724,4,0) then some [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-2080892891570150),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1724S4O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 131 1724 5 0,.corner [1,72057594037927936,7,11,0,2,1,7,10,4,2,0,3,1,1,0,1,0,0] [0]],[0,1,-7,-1792808071758395]⟩
def localLedger : Ledger := fun key => if key = (131,1724,5,0) then some [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-1792808071758395),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1724S5O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,4,4,2,1,7,0] [0],.corner [1,72057594037927936,5,4,2,5,1,7,0] [0],.corner [1,72057594037927936,5,4,2,1,7,10,0] [0]],[0,1,2,3,-7,-2152720621883098,-5,-538180155470775,-1,57772941641565597,1,-6,-19037877553598949,2,-2,24759832132099540]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1724S6O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 131 1724 7 0,.corner [1,72057594037927936,7,11,0,2,1,7,10,4,2,0,3,1,1,0,1,0,0] [0]],[0,1,-7,-2605516131298628]⟩
def localLedger : Ledger := fun key => if key = (131,1724,7,0) then some [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-2605516131298628),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1724S7O0
namespace FifthStrict.CloudRoute.Crop.P131L1738S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(0,7074237752028440),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,5,2,1,8,0] [0],.corner [1,72057594037927936,5,4,5,2,1,7,0] [0],.corner [1,72057594037927936,8,4,0,5,2,1,7,8,10,2,1,5,1,1,5,1,0,0] [0]],[0,1,2,-6,-19037877553598949,-2,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1738S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1738S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(7074237752028440,14148475504056880),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 131 1738 1 0,.corner [3,24584159319483648,5,0,2,1,9,10,0,28874905199343360,5,11,0,2,1,10,0,18598529519100928,5,4,0,2,1,9,0] [0],.corner [1,72057594037927936,8,4,5,2,1,9,7,8,10,2,1,4,1,1,2,1,0,2,1,5,1,1,8,1,0,0] [0]],[0,1,-9,6430498234722191,2,-7,-1166691710827495]⟩
def localLedger : Ledger := fun key => if key = (131,1738,1,0) then some [(61310060517579817,66026219018932111),(7074237752028440,14148475504056880),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,-1166691710827495),(-6799241983428197,-5439393586742557),(4305441243766194,6430498234722191)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1738S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1738S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,5,6,1,9,10,1,1,0] [0],.land 131 1738 2 0,.corner [3,24584159319483648,5,0,2,1,9,10,0,28874905199343360,5,11,0,2,1,10,0,18598529519100928,5,4,0,2,1,9,0] [0]],[0,1,2,-9,6315965571302666,-7,-6502217158068141]⟩
def localLedger : Ledger := fun key => if key = (131,1738,2,0) then some [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-6502217158068141,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,6315965571302666)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1738S2O0
namespace FifthStrict.CloudRoute.Crop.P131L1738S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,5,6,1,9,10,2,1,4,1,1,6,1,0,0] [0],.land 131 1738 3 0,.corner [3,24584159319483648,5,0,2,1,9,10,0,28874905199343360,5,11,0,2,1,10,0,18598529519100928,5,4,0,2,1,9,0] [0]],[0,1,2,-9,6430497514146250,-7,-6047338463608972]⟩
def localLedger : Ledger := fun key => if key = (131,1738,3,0) then some [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-6047338463608972,-4305441243766195),(-6799241983428197,-5439393586742557),(4305441243766194,6430497514146250)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1738S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1738S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 131 1738 4 0,.corner [3,24584159319483648,5,0,2,1,9,10,0,28874905199343360,5,11,0,2,1,10,0,18598529519100928,5,4,0,2,1,9,0] [0],.corner [1,72057594037927936,6,4,2,1,9,7,10,1,1,0] [0]],[0,1,-9,6430497514146250,2,-7,-2088634038897644]⟩
def localLedger : Ledger := fun key => if key = (131,1738,4,0) then some [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,-2088634038897644),(-6799241983428197,-5439393586742557),(4305441243766194,6430497514146250)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1738S4O0
namespace FifthStrict.CloudRoute.Crop.P131L1738S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [3,24584159319483648,5,0,2,1,9,10,0,28874905199343360,5,11,0,2,1,10,0,18598529519100928,5,4,0,2,1,9,0] [10,0,0],.corner [1,72057594037927936,8,4,0,5,2,1,9,7,10,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,4,0,2,1,9,7,10,2,1,4,1,1,2,1,0,0] [0]],[0,1,-4,-24477271140341506,0,2,-4,-24477271140341506,-2,24759832132099540]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1738S5O0
namespace FifthStrict.CloudRoute.Crop.P131L1760S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(21222713256085320,28296951008113761),(221069929750888758,222838489188895868),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(4305441243766194,4843621399236968)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,11,5,6,1,9,10,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,4,11,5,1,9,10,2,1,4,1,1,5,1,0,0] [0]],[0,1,-2,24759832132099540]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1760S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1907S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.land 131 1907 0 0,.corner [1,72057594037927936,7,11,5,2,1,7,8,10,2,0,3,1,1,5,1,0,0] [0]],[0,1,-7,-4177572881418069]⟩
def localLedger : Ledger := fun key => if key = (131,1907,0,0) then some [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4177572881418069),(-10878787173485114,-8159090380113836),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1907S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1907S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.land 131 1907 1 0,.corner [1,72057594037927936,6,11,0,2,1,7,10,1,3,0] [0]],[0,1,2,-7,-5079199291425166,-5,-6119878122951014]⟩
def localLedger : Ledger := fun key => if key = (131,1907,1,0) then some [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-6119878122951014,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-5079199291425166),(-10878787173485114,-8159090380113836),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1907S1O0
namespace FifthStrict.CloudRoute.Crop.P131L2193S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [2,59415027961875200,4,11,2,1,4,0,12642566076052736,5,11,2,1,10,4,0] [0],.corner [1,72057594037927936,6,11,5,6,1,10,4,0] [0],.land 131 2193 0 0,.corner [1,72057594037927936,7,11,5,2,6,1,10,4,2,0,3,1,1,5,1,0,0] [0]],[0,1,2,3,-9,1520841094581044,-7,-10441138170336355,-5,-7454420072754518]⟩
def localLedger : Ledger := fun key => if key = (131,2193,0,0) then some [(60131020892241743,61310060517579817),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-20397725950284588),(-7454420072754518,-6458161865649292),(-19037877553598949,-16318180760227671),(-10441138170336355,-8610882487532389),(-6119317785085377,-5439393586742557),(0,1520841094581044)] else (none)
end FifthStrict.CloudRoute.Crop.P131L2193S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0131Block0004 : List (Ledger × CropRoute.Packet × Box) := [(P131L1724S2O0.localLedger,P131L1724S2O0.packet,P131L1724S2O0.box),(P131L1724S3O0.localLedger,P131L1724S3O0.packet,P131L1724S3O0.box),(P131L1724S4O0.localLedger,P131L1724S4O0.packet,P131L1724S4O0.box),(P131L1724S5O0.localLedger,P131L1724S5O0.packet,P131L1724S5O0.box),(P131L1724S6O0.localLedger,P131L1724S6O0.packet,P131L1724S6O0.box),(P131L1724S7O0.localLedger,P131L1724S7O0.packet,P131L1724S7O0.box),(P131L1738S0O0.localLedger,P131L1738S0O0.packet,P131L1738S0O0.box),(P131L1738S1O0.localLedger,P131L1738S1O0.packet,P131L1738S1O0.box),(P131L1738S2O0.localLedger,P131L1738S2O0.packet,P131L1738S2O0.box),(P131L1738S3O0.localLedger,P131L1738S3O0.packet,P131L1738S3O0.box),(P131L1738S4O0.localLedger,P131L1738S4O0.packet,P131L1738S4O0.box),(P131L1738S5O0.localLedger,P131L1738S5O0.packet,P131L1738S5O0.box),(P131L1760S0O0.localLedger,P131L1760S0O0.packet,P131L1760S0O0.box),(P131L1907S0O0.localLedger,P131L1907S0O0.packet,P131L1907S0O0.box),(P131L1907S1O0.localLedger,P131L1907S1O0.packet,P131L1907S1O0.box),(P131L2193S0O0.localLedger,P131L2193S0O0.packet,P131L2193S0O0.box)]
private theorem batchOK_Part0131Block0004 : CropRoute.batchPackets batchRows_Part0131Block0004 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P131L1724S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1724S2O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1724S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1724S4O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1724S5O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1724S6O0
namespace FifthStrict.CloudRoute.Crop.P131L1724S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1724S7O0
namespace FifthStrict.CloudRoute.Crop.P131L1738S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1738S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1738S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1738S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1738S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1738S2O0
namespace FifthStrict.CloudRoute.Crop.P131L1738S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1738S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1738S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1738S4O0
namespace FifthStrict.CloudRoute.Crop.P131L1738S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1738S5O0
namespace FifthStrict.CloudRoute.Crop.P131L1760S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1760S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1907S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1907S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1907S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1907S1O0
namespace FifthStrict.CloudRoute.Crop.P131L2193S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0004 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0004 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L2193S0O0
