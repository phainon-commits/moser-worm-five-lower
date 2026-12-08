import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L21414S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,1,11,4,7,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,9,1,11,4,0] [0],.land 270 21414 3 0],[0,1,2,-9,255426877041885,-7,8704429097264307]⟩
def localLedger : Ledger := fun key => if key = (270,21414,3,0) then some [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8704429097264307,10763603109415485),(-5439393586742557,-4079545190056918),(255426877041885,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21414S3O0
namespace FifthStrict.CloudRoute.Crop.P270L21418S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10611356628042660),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-4079545190056918,-3399620991714099),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,8,2,5,1,11,4,7,0,2,2,6,1,1,1,1,0,0] [0],.land 270 21418 1 0],[0,1,-7,5582927270034526,0,-5,7377518046669420]⟩
def localLedger : Ledger := fun key => if key = (270,21418,1,0) then some [(9432317002704587,10611356628042660),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,7377518046669420),(-21757574346970227,-19037877553598949),(5582927270034526,8610882487532388),(-4079545190056918,-3399620991714099),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21418S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21431S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 270 21431 3 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,12359722051912012]⟩
def localLedger : Ledger := fun key => if key = (270,21431,3,0) then some [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12359722051912012),(-4079545190056918,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21431S3O0
namespace FifthStrict.CloudRoute.Crop.P270L21432S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,1,11,4,7,2,0,3,1,1,9,1,0,0] [0],.land 270 21432 4 0],[0,1,-7,4919166580826332,0,-5,8572867783221740]⟩
def localLedger : Ledger := fun key => if key = (270,21432,4,0) then some [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8572867783221740),(-21757574346970227,-16318180760227671),(4919166580826332,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21432S4O0
namespace FifthStrict.CloudRoute.Crop.P270L21433S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10611356628042660),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-3399620991714099),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,5,1,11,4,7,2,0,4,1,1,9,1,0,0] [0],.land 270 21433 0 0,.corner [2,59443323780523520,6,0,2,10,1,11,4,2,2,5,1,1,1,1,0,0,12614270257404416,5,0,2,1,11,4,0] [0]],[0,1,-7,5974255490007884,2,-5,10838218027465820]⟩
def localLedger : Ledger := fun key => if key = (270,21433,0,0) then some [(9432317002704587,10611356628042660),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10838218027465820),(-19037877553598949,-16318180760227671),(5974255490007884,8610882487532388),(-4079545190056918,-3399620991714099),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21433S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21433S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,1,11,4,2,0,3,1,1,9,1,0,0] [0],.land 270 21433 1 0,.corner [2,59443323780523520,6,0,2,10,1,11,4,2,2,5,1,1,1,1,0,0,12614270257404416,5,0,2,1,11,4,0] [4,0,0]],[0,1,-7,5556369723175907,2,-5,11455172265314797]⟩
def localLedger : Ledger := fun key => if key = (270,21433,1,0) then some [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,11455172265314797),(-16318180760227671,-10878787173485114),(5556369723175907,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21433S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21433S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 270 21433 2 0,.corner [2,59443323780523520,6,0,2,10,1,11,4,2,2,5,1,1,1,1,0,0,12614270257404416,5,0,2,1,11,4,0] [0]],[0,1,-5,12122032872218503]⟩
def localLedger : Ledger := fun key => if key = (270,21433,2,0) then some [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12122032872218503),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21433S2O0
namespace FifthStrict.CloudRoute.Crop.P270L21433S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,10,1,11,4,7,2,3,7,1,1,1,1,0,0] [0],.land 270 21433 8 0,.corner [2,59443323780523520,6,0,2,10,1,11,4,2,2,5,1,1,1,1,0,0,12614270257404416,5,0,2,1,11,4,0] [0]],[0,1,-7,8620579277962072,2,-5,12511654047789103]⟩
def localLedger : Ledger := fun key => if key = (270,21433,8,0) then some [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12511654047789103),(-21757574346970227,-16318180760227671),(8620579277962072,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21433S8O0
namespace FifthStrict.CloudRoute.Crop.P270L21607S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-5099431487571148),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,2,8,5,1,11,4,7,9,1,2,0] [0],.land 270 21607 0 0,.corner [1,72057594037927936,6,11,4,0,2,10,1,2,0,3,1,1,4,1,0,0] [0]],[0,1,-7,6692341119937212,2,-5,10067250049847996]⟩
def localLedger : Ledger := fun key => if key = (270,21607,0,0) then some [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10067250049847996),(-17678029156913310,-16318180760227671),(6692341119937212,8610882487532388),(-5439393586742557,-5099431487571148),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21607S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21607S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,5,1,11,4,0,1,1,0] [0],.land 270 21607 1 0,.corner [1,72057594037927936,6,11,4,0,2,10,1,2,0,3,1,1,4,1,0,0] [0]],[0,1,-7,6535285108548085,2,-5,10055760466478649]⟩
def localLedger : Ledger := fun key => if key = (270,21607,1,0) then some [(11790396253380733,14148475504056880),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10055760466478649),(-16318180760227671,-13598483966856393),(6535285108548085,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21607S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21607S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,2,8,5,1,11,4,7,0,1,4,0] [0],.land 270 21607 2 0,.corner [1,72057594037927936,6,11,4,0,2,10,1,2,0,3,1,1,4,1,0,0] [9,0,0]],[0,1,-7,7286205942928617,2,-5,9685825425599211]⟩
def localLedger : Ledger := fun key => if key = (270,21607,2,0) then some [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9685825425599211),(-19037877553598949,-16318180760227671),(7286205942928617,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21607S2O0
namespace FifthStrict.CloudRoute.Crop.P270L21607S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,5,1,11,4,0,1,4,0] [0],.land 270 21607 3 0,.corner [1,72057594037927936,6,2,8,1,11,4,0,1,1,0] [0]],[0,1,-7,7480223897179499,2,-5,9507660142036673]⟩
def localLedger : Ledger := fun key => if key = (270,21607,3,0) then some [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9507660142036673),(-16318180760227671,-13598483966856393),(7480223897179499,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21607S3O0
namespace FifthStrict.CloudRoute.Crop.P270L21664S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,8,1,11,4,7,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,9,0,9,2,8,5,1,11,4,7,2,0,4,1,1,9,1,0,2,0,3,1,1,1,1,0,0] [0],.land 270 21664 0 0,.corner [1,72057594037927936,8,0,9,8,5,1,11,4,7,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,-7,9720488010635215,-6,-18739975246887496,3,-5,11822433248879487]⟩
def localLedger : Ledger := fun key => if key = (270,21664,0,0) then some [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11822433248879487),(-18739975246887496,-16318180760227671),(9720488010635215,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21664S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21721S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-5269412537156853),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [3,12463728830490880,7,11,4,12,0,2,10,1,2,0,3,1,1,4,1,0,0,47850735548794368,7,11,4,0,9,2,10,1,2,0,4,1,1,4,1,0,0,11743129658642688,7,11,4,12,0,9,2,1,2,1,5,1,1,12,1,0,0] [4,0,0],.land 270 21721 0 0],[0,1,-5,8885515595689143]⟩
def localLedger : Ledger := fun key => if key = (270,21721,0,0) then some [(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(8885515595689143,10763603109415485),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-5269412537156853),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21721S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21809S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(2152720621883097,2421810699618484)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,11,4,0] [0],.land 270 21809 0 0],[0,1,-5,8953602095719640]⟩
def localLedger : Ledger := fun key => if key = (270,21809,0,0) then some [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(8953602095719640,10763603109415485),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(2152720621883097,2421810699618484)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21809S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21906S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,0,8,5,1,11,4,7,2,2,6,1,1,5,1,0,0] [0],.land 270 21906 8 0],[0,1,-7,320010657426199,0,-5,6650886386087193]⟩
def localLedger : Ledger := fun key => if key = (270,21906,8,0) then some [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6650886386087193),(-21757574346970227,-16318180760227671),(320010657426199,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L21906S8O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0067 : List (Ledger × CropRoute.Packet × Box) := [(P270L21414S3O0.localLedger,P270L21414S3O0.packet,P270L21414S3O0.box),(P270L21418S1O0.localLedger,P270L21418S1O0.packet,P270L21418S1O0.box),(P270L21431S3O0.localLedger,P270L21431S3O0.packet,P270L21431S3O0.box),(P270L21432S4O0.localLedger,P270L21432S4O0.packet,P270L21432S4O0.box),(P270L21433S0O0.localLedger,P270L21433S0O0.packet,P270L21433S0O0.box),(P270L21433S1O0.localLedger,P270L21433S1O0.packet,P270L21433S1O0.box),(P270L21433S2O0.localLedger,P270L21433S2O0.packet,P270L21433S2O0.box),(P270L21433S8O0.localLedger,P270L21433S8O0.packet,P270L21433S8O0.box),(P270L21607S0O0.localLedger,P270L21607S0O0.packet,P270L21607S0O0.box),(P270L21607S1O0.localLedger,P270L21607S1O0.packet,P270L21607S1O0.box),(P270L21607S2O0.localLedger,P270L21607S2O0.packet,P270L21607S2O0.box),(P270L21607S3O0.localLedger,P270L21607S3O0.packet,P270L21607S3O0.box),(P270L21664S0O0.localLedger,P270L21664S0O0.packet,P270L21664S0O0.box),(P270L21721S0O0.localLedger,P270L21721S0O0.packet,P270L21721S0O0.box),(P270L21809S0O0.localLedger,P270L21809S0O0.packet,P270L21809S0O0.box),(P270L21906S8O0.localLedger,P270L21906S8O0.packet,P270L21906S8O0.box)]
private theorem batchOK_Part0270Block0067 : CropRoute.batchPackets batchRows_Part0270Block0067 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L21414S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21414S3O0
namespace FifthStrict.CloudRoute.Crop.P270L21418S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21418S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21431S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21431S3O0
namespace FifthStrict.CloudRoute.Crop.P270L21432S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21432S4O0
namespace FifthStrict.CloudRoute.Crop.P270L21433S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21433S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21433S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21433S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21433S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21433S2O0
namespace FifthStrict.CloudRoute.Crop.P270L21433S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21433S8O0
namespace FifthStrict.CloudRoute.Crop.P270L21607S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21607S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21607S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21607S1O0
namespace FifthStrict.CloudRoute.Crop.P270L21607S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21607S2O0
namespace FifthStrict.CloudRoute.Crop.P270L21607S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21607S3O0
namespace FifthStrict.CloudRoute.Crop.P270L21664S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21664S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21721S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21721S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21809S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21809S0O0
namespace FifthStrict.CloudRoute.Crop.P270L21906S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0067 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0067 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L21906S8O0
