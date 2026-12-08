import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L18055S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,4,7,0] [0],.land 270 18055 0 0],[0,1,-7,9345062181090088]⟩
def localLedger : Ledger := fun key => if key = (270,18055,0,0) then some [(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(9345062181090088,10763603109415485),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18055S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18055S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,6,4,0] [0],.land 270 18055 5 0],[0,1,0,-7,12868128009526315,-5,11102183729401199]⟩
def localLedger : Ledger := fun key => if key = (270,18055,5,0) then some [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11102183729401199,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12868128009526315),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18055S5O0
namespace FifthStrict.CloudRoute.Crop.P270L18055S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,6,4,0] [0],.corner [1,72057594037927936,5,9,8,1,6,4,0] [0],.corner [1,72057594037927936,5,9,10,1,6,4,0] [0],.land 270 18055 7 0,.corner [1,72057594037927936,6,9,1,11,6,4,7,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,6,4,7,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,1,11,6,4,0] [0],.corner [1,72057594037927936,7,9,2,8,10,1,6,4,2,2,5,1,1,10,1,0,0] [0]],[0,0,1,2,3,-9,876507132725474,0,4,-3,10611356628042660,5,4,-3,10611356628042660,-2,130873398412526144,-7,11800624297467968,-7,10775811106997391,0,6,-3,10611356628042660,7,6,-3,10611356628042660,-2,130873398412526144,-6,-14409160362532725,-5,12027315326583467,-4,-20787392341995446]⟩
def localLedger : Ledger := fun key => if key = (270,18055,7,0) then some [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-20787392341995446,-19037877553598949),(12027315326583467,12916323731298582),(-16318180760227671,-14409160362532725),(10775811106997391,11800624297467968),(-8159090380113836,-5439393586742557),(876507132725474,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18055S7O0
namespace FifthStrict.CloudRoute.Crop.P270L18296S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 270 18296 0 0,.corner [1,72057594037927936,7,9,2,1,11,6,4,7,0] [0]],[0,1,-7,10554171315223950]⟩
def localLedger : Ledger := fun key => if key = (270,18296,0,0) then some [(9432317002704587,14148475504056880),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(8610882487532388,10554171315223950),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18296S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18394S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,11053496487544437),(-17678029156913310,-16318180760227671),(10763603109415485,11032693187150872),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,5,1,11,4,7,0,1,1,0] [0],.land 270 18394 0 0],[0,1,-7,8990087737884805]⟩
def localLedger : Ledger := fun key => if key = (270,18394,0,0) then some [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,11053496487544437),(-17678029156913310,-16318180760227671),(10763603109415485,11032693187150872),(-14958332363542032,-13598483966856393),(8990087737884805,10763603109415485),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18394S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18412S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17096074567402063),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,4,7,2,1,4,1,1,5,1,0,0] [0],.land 270 18412 0 0],[0,1,-7,6788298056189700]⟩
def localLedger : Ledger := fun key => if key = (270,18412,0,0) then some [(16506554754733027,17096074567402063),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(6788298056189700,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18412S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18412S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,35932007075540224,4,0,2,1,4,0,1139473752228608,5,9,1,11,4,7,0,34986113210159104,5,9,8,1,4,7,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L18412S3O0
namespace FifthStrict.CloudRoute.Crop.P270L18412S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 18412 4 0,.corner [1,72057594037927936,5,9,8,1,4,7,0] [0]],[0,1,-5,10702087541385307]⟩
def localLedger : Ledger := fun key => if key = (270,18412,4,0) then some [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10702087541385307),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18412S4O0
namespace FifthStrict.CloudRoute.Crop.P270L18420S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,1,6,4,12,1,3,0] [0],.land 270 18420 7 0,.corner [1,72057594037927936,6,9,2,1,6,4,12,2,1,4,1,1,1,1,0,0] [0]],[0,1,2,-7,10581616611641116,-5,9075230991000020]⟩
def localLedger : Ledger := fun key => if key = (270,18420,7,0) then some [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9075230991000020,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10581616611641116),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18420S7O0
namespace FifthStrict.CloudRoute.Crop.P270L18429S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,4,7,0] [0],.land 270 18429 0 0],[0,1,-7,8882301106419111]⟩
def localLedger : Ledger := fun key => if key = (270,18429,0,0) then some [(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8882301106419111,10763603109415485),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18429S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18429S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,6,4,0] [0],.corner [1,72057594037927936,6,9,2,1,6,4,12,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,6,4,12,1,3,0] [0],.land 270 18429 9 0,.corner [1,72057594037927936,5,9,1,6,4,12,0] [0],.corner [1,72057594037927936,7,9,2,10,1,6,4,12,2,1,5,1,1,10,1,0,0] [0]],[0,1,2,3,-9,526553662672754,0,4,-3,10611356628042660,5,4,-3,10611356628042660,-2,123799160660497704,-7,12160379041461727,0,4,-3,10611356628042660,5,4,-3,10611356628042660,-2,123799160660497704,-6,-10980567083911805,-5,11720997773752295,-4,-18596780954863445]⟩
def localLedger : Ledger := fun key => if key = (270,18429,9,0) then some [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-18596780954863445,-16318180760227671),(11720997773752295,12916323731298582),(-13598483966856393,-10980567083911805),(10763603109415485,12160379041461727),(-8159090380113836,-5439393586742557),(526553662672754,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18429S9O0
namespace FifthStrict.CloudRoute.Crop.P270L18644S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,10,1,4,7,1,4,0] [0],.corner [1,72057594037927936,6,9,5,1,4,7,12,1,1,0] [0],.corner [1,72057594037927936,6,9,10,1,4,7,0,1,1,0] [0],.land 270 18644 0 0,.corner [2,68398591112199936,7,12,9,2,10,1,11,4,0,3659002925728000,6,12,9,10,1,11,4,0] [0]],[0,1,2,3,-9,1158799963128461,-7,9597959836581242,-6,-15983971153896297,4,-5,11699045427728641]⟩
def localLedger : Ledger := fun key => if key = (270,18644,0,0) then some [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,11699045427728641),(-15983971153896297,-13598483966856393),(9597959836581242,10763603109415485),(-6799241983428197,-5439393586742557),(1158799963128461,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18644S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18644S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,8,5,1,4,7,12,2,1,4,1,1,5,1,0,0] [0],.land 270 18644 1 0],[0,1,-7,9057886728115091]⟩
def localLedger : Ledger := fun key => if key = (270,18644,1,0) then some [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(9057886728115091,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18644S1O0
namespace FifthStrict.CloudRoute.Crop.P270L18800S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,8,1,11,4,7,12,2,0,3,1,1,8,1,0,0] [0],.land 270 18800 2 0],[0,1,-7,9565506537378440]⟩
def localLedger : Ledger := fun key => if key = (270,18800,2,0) then some [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(9565506537378440,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18800S2O0
namespace FifthStrict.CloudRoute.Crop.P270L18806S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17096074567402063),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 270 18806 1 0,.corner [1,72057594037927936,7,9,8,5,1,4,7,12,2,1,4,1,1,5,1,0,0] [0]],[0,1,-5,10747246035568876]⟩
def localLedger : Ledger := fun key => if key = (270,18806,1,0) then some [(16506554754733027,17096074567402063),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10747246035568876),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18806S1O0
namespace FifthStrict.CloudRoute.Crop.P270L18806S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,8,1,4,7,0] [0],.land 270 18806 4 0],[0,1,-7,6636877669230279,0,-5,9703861441386905]⟩
def localLedger : Ledger := fun key => if key = (270,18806,4,0) then some [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9703861441386905),(-19037877553598949,-16318180760227671),(6636877669230279,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18806S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0062 : List (Ledger × CropRoute.Packet × Box) := [(P270L18055S0O0.localLedger,P270L18055S0O0.packet,P270L18055S0O0.box),(P270L18055S5O0.localLedger,P270L18055S5O0.packet,P270L18055S5O0.box),(P270L18055S7O0.localLedger,P270L18055S7O0.packet,P270L18055S7O0.box),(P270L18296S0O0.localLedger,P270L18296S0O0.packet,P270L18296S0O0.box),(P270L18394S0O0.localLedger,P270L18394S0O0.packet,P270L18394S0O0.box),(P270L18412S0O0.localLedger,P270L18412S0O0.packet,P270L18412S0O0.box),(P270L18412S3O0.localLedger,P270L18412S3O0.packet,P270L18412S3O0.box),(P270L18412S4O0.localLedger,P270L18412S4O0.packet,P270L18412S4O0.box),(P270L18420S7O0.localLedger,P270L18420S7O0.packet,P270L18420S7O0.box),(P270L18429S0O0.localLedger,P270L18429S0O0.packet,P270L18429S0O0.box),(P270L18429S9O0.localLedger,P270L18429S9O0.packet,P270L18429S9O0.box),(P270L18644S0O0.localLedger,P270L18644S0O0.packet,P270L18644S0O0.box),(P270L18644S1O0.localLedger,P270L18644S1O0.packet,P270L18644S1O0.box),(P270L18800S2O0.localLedger,P270L18800S2O0.packet,P270L18800S2O0.box),(P270L18806S1O0.localLedger,P270L18806S1O0.packet,P270L18806S1O0.box),(P270L18806S4O0.localLedger,P270L18806S4O0.packet,P270L18806S4O0.box)]
private theorem batchOK_Part0270Block0062 : CropRoute.batchPackets batchRows_Part0270Block0062 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L18055S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18055S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18055S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18055S5O0
namespace FifthStrict.CloudRoute.Crop.P270L18055S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18055S7O0
namespace FifthStrict.CloudRoute.Crop.P270L18296S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18296S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18394S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18394S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18412S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18412S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18412S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18412S3O0
namespace FifthStrict.CloudRoute.Crop.P270L18412S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18412S4O0
namespace FifthStrict.CloudRoute.Crop.P270L18420S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18420S7O0
namespace FifthStrict.CloudRoute.Crop.P270L18429S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18429S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18429S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18429S9O0
namespace FifthStrict.CloudRoute.Crop.P270L18644S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18644S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18644S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18644S1O0
namespace FifthStrict.CloudRoute.Crop.P270L18800S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18800S2O0
namespace FifthStrict.CloudRoute.Crop.P270L18806S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18806S1O0
namespace FifthStrict.CloudRoute.Crop.P270L18806S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0062 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0062 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18806S4O0
