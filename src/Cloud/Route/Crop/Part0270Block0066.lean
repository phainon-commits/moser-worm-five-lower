import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L21006S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,1,11,4,7,1,2,0] [0],.land 270 21006 1 0,.corner [1,72057594037927936,7,0,8,5,10,1,4,7,2,2,5,1,1,10,1,0,0] [0]],[0,1,-7,5103518729412966,2,-5,11723541406821835]⟩
def localLedger : Ledger := fun key => if key = (270,21006,1,0) then some [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,11723541406821835),(-21757574346970227,-16318180760227671),(5103518729412966,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21006S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21006S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 21006 3 0,.corner [1,72057594037927936,5,0,8,10,1,4,0] [0]],[0,1,-5,11567153369329439]⟩
def localLedger : Ledger := fun key => if key = (270,21006,3,0) then some [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,11567153369329439),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21006S3O0
namespace FifthStrict.CloudRoute.Crop.P270L21172S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10611356628042660),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-5099431487571148),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,5,10,1,4,7,2,0,4,1,1,8,1,0,0] [0],.land 270 21172 0 0],[0,1,-7,6845935484508758]⟩
def localLedger : Ledger := fun key => if key = (270,21172,0,0) then some [(9432317002704587,10611356628042660),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(6845935484508758,8610882487532388),(-5439393586742557,-5099431487571148),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21172S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21172S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,8,10,1,4,7,1,4,0] [0],.corner [1,72057594037927936,6,2,8,10,1,4,7,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,10,1,11,4,0,2,0] [0],.land 270 21172 1 0],[0,1,2,3,-9,238422726000815,-7,7691755449661300,-6,-18291769085636240,1,-5,9150683218293076]⟩
def localLedger : Ledger := fun key => if key = (270,21172,1,0) then some [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9150683218293076),(-18291769085636240,-16318180760227671),(7691755449661300,8610882487532388),(-5439393586742557,-4079545190056918),(238422726000815,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21172S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21236S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 270 21236 0 0,.corner [1,72057594037927936,7,0,9,2,10,1,11,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-5,10356719096041220]⟩
def localLedger : Ledger := fun key => if key = (270,21236,0,0) then some [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10356719096041220),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21236S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21236S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,8,5,1,11,4,0,2,0,4,1,1,2,1,0,0] [0],.land 270 21236 1 0,.corner [1,72057594037927936,7,0,9,2,10,1,11,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,7138735753274355,2,-5,9596061839554284]⟩
def localLedger : Ledger := fun key => if key = (270,21236,1,0) then some [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9596061839554284),(-16318180760227671,-13598483966856393),(7138735753274355,8610882487532388),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21236S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21236S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,9,2,8,10,1,11,4,7,0,2,2,6,1,1,10,1,0,2,1,5,1,1,0,1,0,0] [0],.land 270 21236 2 0,.corner [1,72057594037927936,7,0,9,2,10,1,11,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,6584163936311833,2,-5,10385319475690814]⟩
def localLedger : Ledger := fun key => if key = (270,21236,2,0) then some [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10385319475690814),(-16318180760227671,-13598483966856393),(6584163936311833,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21236S2O0
namespace FifthStrict.CloudRoute.Crop.P270L21328S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,4,0,2,10,1,2,0,3,1,1,4,1,0,0] [0],.land 270 21328 1 0,.corner [1,72057594037927936,7,2,9,1,11,6,4,0,2,2,6,1,1,11,1,0,0] [0]],[0,1,-9,700461783579532,2,-7,12506661897674155]⟩
def localLedger : Ledger := fun key => if key = (270,21328,1,0) then some [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12506661897674155),(-5439393586742557,-4079545190056918),(700461783579532,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21328S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21328S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,4,0,2,10,1,2,0,3,1,1,4,1,0,0] [0],.land 270 21328 3 0,.corner [1,72057594037927936,7,2,9,1,11,6,4,0,2,2,6,1,1,11,1,0,0] [0]],[0,1,-9,583137608966977,2,-7,10492888493222514]⟩
def localLedger : Ledger := fun key => if key = (270,21328,3,0) then some [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10492888493222514),(-5439393586742557,-4079545190056918),(583137608966977,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21328S3O0
namespace FifthStrict.CloudRoute.Crop.P270L21331S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-5099431487571148),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,5,1,11,4,7,0,1,1,0] [0],.land 270 21331 0 0,.corner [1,72057594037927936,6,0,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0]],[0,1,-7,7467394763136986,2,-5,9652005914413450]⟩
def localLedger : Ledger := fun key => if key = (270,21331,0,0) then some [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9652005914413450),(-19037877553598949,-16318180760227671),(7467394763136986,8610882487532388),(-5439393586742557,-5099431487571148),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21331S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21344S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(113187804032455044,116724922908469264),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-5099431487571148),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,5,1,11,4,7,0,1,1,0] [0],.land 270 21344 0 0],[0,1,-7,8804528624598035]⟩
def localLedger : Ledger := fun key => if key = (270,21344,0,0) then some [(11790396253380733,12969435878718806),(113187804032455044,116724922908469264),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8804528624598035,10763603109415485),(-5439393586742557,-5099431487571148),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21344S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21368S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,1,11,4,7,1,5,0] [0],.land 270 21368 1 0],[0,1,-7,8918438710405072]⟩
def localLedger : Ledger := fun key => if key = (270,21368,1,0) then some [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8918438710405072,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21368S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21410S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(113187804032455044,116724922908469264),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-5099431487571148),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,5,10,1,4,7,0,2,1,4,1,1,10,1,0,0] [0],.land 270 21410 0 0],[0,1,-7,10943482643140186]⟩
def localLedger : Ledger := fun key => if key = (270,21410,0,0) then some [(11790396253380733,12969435878718806),(113187804032455044,116724922908469264),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(10943482643140186,12916323731298582),(-5439393586742557,-5099431487571148),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21410S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21414S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(123799160660497704,127336279536511924),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,1,11,4,0] [0],.land 270 21414 0 0],[0,1,-9,311024354873729]⟩
def localLedger : Ledger := fun key => if key = (270,21414,0,0) then some [(9432317002704587,14148475504056880),(123799160660497704,127336279536511924),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(311024354873729,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21414S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21414S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(120262041784483484,123799160660497704),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,1,11,4,0] [0],.land 270 21414 1 0],[0,1,-9,199844531304789]⟩
def localLedger : Ledger := fun key => if key = (270,21414,1,0) then some [(9432317002704587,14148475504056880),(120262041784483484,123799160660497704),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(199844531304789,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21414S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21414S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,1,11,4,0] [0],.land 270 21414 2 0],[0,1,-9,72293942946372]⟩
def localLedger : Ledger := fun key => if key = (270,21414,2,0) then some [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(72293942946372,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21414S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0066 : List (Ledger × CropRoute.Packet × Box) := [(P270L21006S1O0.localLedger,P270L21006S1O0.packet,P270L21006S1O0.box),(P270L21006S3O0.localLedger,P270L21006S3O0.packet,P270L21006S3O0.box),(P270L21172S0O0.localLedger,P270L21172S0O0.packet,P270L21172S0O0.box),(P270L21172S1O0.localLedger,P270L21172S1O0.packet,P270L21172S1O0.box),(P270L21236S0O0.localLedger,P270L21236S0O0.packet,P270L21236S0O0.box),(P270L21236S1O0.localLedger,P270L21236S1O0.packet,P270L21236S1O0.box),(P270L21236S2O0.localLedger,P270L21236S2O0.packet,P270L21236S2O0.box),(P270L21328S1O0.localLedger,P270L21328S1O0.packet,P270L21328S1O0.box),(P270L21328S3O0.localLedger,P270L21328S3O0.packet,P270L21328S3O0.box),(P270L21331S0O0.localLedger,P270L21331S0O0.packet,P270L21331S0O0.box),(P270L21344S0O0.localLedger,P270L21344S0O0.packet,P270L21344S0O0.box),(P270L21368S1O0.localLedger,P270L21368S1O0.packet,P270L21368S1O0.box),(P270L21410S0O0.localLedger,P270L21410S0O0.packet,P270L21410S0O0.box),(P270L21414S0O0.localLedger,P270L21414S0O0.packet,P270L21414S0O0.box),(P270L21414S1O0.localLedger,P270L21414S1O0.packet,P270L21414S1O0.box),(P270L21414S2O0.localLedger,P270L21414S2O0.packet,P270L21414S2O0.box)]
private theorem batchOK_Part0270Block0066 : CropRoute.batchPackets batchRows_Part0270Block0066 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L21006S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21006S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21006S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21006S3O0
namespace FifthStrict.CloudRoute.Crop.P270L21172S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21172S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21172S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21172S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21236S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21236S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21236S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21236S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21236S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21236S2O0
namespace FifthStrict.CloudRoute.Crop.P270L21328S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21328S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21328S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21328S3O0
namespace FifthStrict.CloudRoute.Crop.P270L21331S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21331S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21344S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21344S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21368S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21368S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21410S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21410S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21414S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21414S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21414S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21414S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21414S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0066 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0066 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21414S2O0
