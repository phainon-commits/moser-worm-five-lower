import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L18827S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,5,10,1,4,7,12,2,1,4,1,1,10,1,0,0] [10,0,6,0,9,0,5,0,8,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L18827S1O0
namespace FifthStrict.CloudRoute.Crop.P270L18896S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 270 18896 0 0,.corner [1,72057594037927936,6,9,1,6,4,7,12,0] [0],.corner [1,72057594037927936,4,9,1,4,12,0] [0]],[0,1,-7,12710999940543150,2,-5,11404442277960215]⟩
def localLedger : Ledger := fun key => if key = (270,18896,0,0) then some [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-13598483966856393,-12238635570170754),(10763603109415485,11404442277960215),(-13598483966856393,-10878787173485114),(8610882487532388,12710999940543150),(-8159090380113836,-6799241983428197),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18896S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18896S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,9,1,4,7,0] [0],.corner [1,72057594037927936,6,9,8,1,4,7,12,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,9,1,4,12,0] [0],.land 270 18896 1 0,.corner [1,72057594037927936,6,9,1,6,4,7,12,2,0,3,1,1,1,1,0,0] [0]],[0,1,2,3,-9,142349777021926,4,-7,12851801199869201,-7,8682431354956408,-6,-15768334480282156,2,-5,12115820066460553]⟩
def localLedger : Ledger := fun key => if key = (270,18896,1,0) then some [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12115820066460553),(-15768334480282156,-10878787173485114),(8682431354956408,12851801199869201),(-8159090380113836,-6799241983428197),(142349777021926,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18896S1O0
namespace FifthStrict.CloudRoute.Crop.P270L18896S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [2,57136541686475776,5,9,1,4,7,12,0,14921052351452160,5,9,8,1,4,12,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L18896S2O0
namespace FifthStrict.CloudRoute.Crop.P270L18896S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,9,1,4,12,0] [0],.land 270 18896 3 0,.corner [1,72057594037927936,5,9,1,6,4,12,0] [0]],[0,1,-9,92542126871030,2,-7,12119496444908368,0,-5,12119265140031507]⟩
def localLedger : Ledger := fun key => if key = (270,18896,3,0) then some [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12119265140031507),(-10878787173485114,-5439393586742557),(8610882487532388,12119496444908368),(-8159090380113836,-6799241983428197),(92542126871030,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18896S3O0
namespace FifthStrict.CloudRoute.Crop.P270L18927S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,11495636347046215),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,1,11,4,12,0] [0],.land 270 18927 0 0],[0,1,-7,9023919498861552]⟩
def localLedger : Ledger := fun key => if key = (270,18927,0,0) then some [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,11495636347046215),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(9023919498861552,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18927S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18927S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,8,1,11,4,7,12,1,1,0] [0],.land 270 18927 2 0],[0,1,-7,8972457406351545]⟩
def localLedger : Ledger := fun key => if key = (270,18927,2,0) then some [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8972457406351545,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18927S2O0
namespace FifthStrict.CloudRoute.Crop.P270L18927S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,8,1,11,4,7,12,2,0,3,1,1,8,1,0,0] [0],.land 270 18927 3 0,.corner [3,48495633836052992,5,9,1,11,4,12,0,14535500845672448,4,9,1,4,12,0,9026459356202496,5,9,2,1,11,4,0] [0]],[0,1,-7,10739236113415619,2,-5,12453218941904045]⟩
def localLedger : Ledger := fun key => if key = (270,18927,3,0) then some [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12453218941904045),(-16318180760227671,-10878787173485114),(10739236113415619,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L18927S3O0
namespace FifthStrict.CloudRoute.Crop.P270L19258S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,8,5,1,11,4,7,12,2,0,4,1,1,8,1,0,0] [0],.land 270 19258 0 0,.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,2,6,1,1,10,1,0,0] [0],.corner [1,72057594037927936,8,9,8,5,1,11,4,7,12,2,1,5,1,1,5,1,0,0] [0]],[0,1,2,-9,4286654387848626,-7,9580125582056855,3,-5,11940205621726958]⟩
def localLedger : Ledger := fun key => if key = (270,19258,0,0) then some [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-13598483966856393,-12238635570170754),(10763603109415485,11940205621726958),(-16318180760227671,-13598483966856393),(9580125582056855,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4286654387848626)] else (none)
end FifthStrict.CloudRoute.Crop.P270L19258S0O0
namespace FifthStrict.CloudRoute.Crop.P270L19339S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,8,5,1,11,4,7,12,2,0,4,1,1,8,1,0,0] [0],.land 270 19339 0 0],[0,1,-7,8703049914914421,0,-5,12511799604129059]⟩
def localLedger : Ledger := fun key => if key = (270,19339,0,0) then some [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12511799604129059),(-13598483966856393,-10878787173485114),(8703049914914421,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L19339S0O0
namespace FifthStrict.CloudRoute.Crop.P270L19339S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 19339 1 0,.corner [1,72057594037927936,8,9,8,5,1,11,4,7,12,2,1,5,1,1,5,1,0,0] [0]],[0,1,-5,12762353226086160]⟩
def localLedger : Ledger := fun key => if key = (270,19339,1,0) then some [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12762353226086160),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L19339S1O0
namespace FifthStrict.CloudRoute.Crop.P270L19339S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,7,0] [0],.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,2,6,1,1,10,1,0,0] [0],.corner [3,10360309619822080,6,7,9,8,1,11,4,0,40830995358315520,5,9,1,11,4,7,0,20866289059790336,5,9,8,1,4,7,0] [0],.corner [1,72057594037927936,5,9,8,1,4,7,0] [0]],[0,1,2,-3,8842797190035550,3,-2,132641957850533254,-2,130873398412526144]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L19339S3O0
namespace FifthStrict.CloudRoute.Crop.P270L19349S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 19349 0 0,.corner [1,72057594037927936,7,9,8,5,1,11,4,12,1,6,0] [0]],[0,1,-5,12513799922939552]⟩
def localLedger : Ledger := fun key => if key = (270,19349,0,0) then some [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12513799922939552),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L19349S0O0
namespace FifthStrict.CloudRoute.Crop.P270L19349S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 19349 1 0,.corner [1,72057594037927936,7,9,8,5,1,11,4,12,1,6,0] [0]],[0,1,-5,12772188367096397]⟩
def localLedger : Ledger := fun key => if key = (270,19349,1,0) then some [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12772188367096397),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L19349S1O0
namespace FifthStrict.CloudRoute.Crop.P270L19791S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(10169216768540882,10611356628042660),(-9518938776799475,-8159090380113836),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,8,5,1,4,7,12,0,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,9,10,1,4,7,12,0,1,1,0] [0],.land 270 19791 0 0,.corner [1,72057594037927936,8,9,8,10,1,4,7,12,0,2,0,4,1,1,8,1,0,0] [0]],[0,1,2,-9,1377119340968634,-7,9453268908329023,3,-5,11470534944363684]⟩
def localLedger : Ledger := fun key => if key = (270,19791,0,0) then some [(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(10169216768540882,10611356628042660),(-9518938776799475,-8159090380113836),(10763603109415485,11470534944363684),(-10878787173485114,-9518938776799475),(9453268908329023,10763603109415485),(-6119317785085377,-5439393586742557),(1377119340968634,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L19791S0O0
namespace FifthStrict.CloudRoute.Crop.P270L19791S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-9518938776799475,-8159090380113836),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,8,5,1,4,7,12,2,1,4,1,1,5,1,0,0] [0],.land 270 19791 1 0],[0,1,-7,8979738826229078]⟩
def localLedger : Ledger := fun key => if key = (270,19791,1,0) then some [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-9518938776799475,-8159090380113836),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8979738826229078,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L19791S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0063 : List (Ledger × CropRoute.Packet × Box) := [(P270L18827S1O0.localLedger,P270L18827S1O0.packet,P270L18827S1O0.box),(P270L18896S0O0.localLedger,P270L18896S0O0.packet,P270L18896S0O0.box),(P270L18896S1O0.localLedger,P270L18896S1O0.packet,P270L18896S1O0.box),(P270L18896S2O0.localLedger,P270L18896S2O0.packet,P270L18896S2O0.box),(P270L18896S3O0.localLedger,P270L18896S3O0.packet,P270L18896S3O0.box),(P270L18927S0O0.localLedger,P270L18927S0O0.packet,P270L18927S0O0.box),(P270L18927S2O0.localLedger,P270L18927S2O0.packet,P270L18927S2O0.box),(P270L18927S3O0.localLedger,P270L18927S3O0.packet,P270L18927S3O0.box),(P270L19258S0O0.localLedger,P270L19258S0O0.packet,P270L19258S0O0.box),(P270L19339S0O0.localLedger,P270L19339S0O0.packet,P270L19339S0O0.box),(P270L19339S1O0.localLedger,P270L19339S1O0.packet,P270L19339S1O0.box),(P270L19339S3O0.localLedger,P270L19339S3O0.packet,P270L19339S3O0.box),(P270L19349S0O0.localLedger,P270L19349S0O0.packet,P270L19349S0O0.box),(P270L19349S1O0.localLedger,P270L19349S1O0.packet,P270L19349S1O0.box),(P270L19791S0O0.localLedger,P270L19791S0O0.packet,P270L19791S0O0.box),(P270L19791S1O0.localLedger,P270L19791S1O0.packet,P270L19791S1O0.box)]
private theorem batchOK_Part0270Block0063 : CropRoute.batchPackets batchRows_Part0270Block0063 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L18827S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18827S1O0
namespace FifthStrict.CloudRoute.Crop.P270L18896S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18896S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18896S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18896S1O0
namespace FifthStrict.CloudRoute.Crop.P270L18896S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18896S2O0
namespace FifthStrict.CloudRoute.Crop.P270L18896S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18896S3O0
namespace FifthStrict.CloudRoute.Crop.P270L18927S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18927S0O0
namespace FifthStrict.CloudRoute.Crop.P270L18927S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18927S2O0
namespace FifthStrict.CloudRoute.Crop.P270L18927S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L18927S3O0
namespace FifthStrict.CloudRoute.Crop.P270L19258S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L19258S0O0
namespace FifthStrict.CloudRoute.Crop.P270L19339S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L19339S0O0
namespace FifthStrict.CloudRoute.Crop.P270L19339S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L19339S1O0
namespace FifthStrict.CloudRoute.Crop.P270L19339S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L19339S3O0
namespace FifthStrict.CloudRoute.Crop.P270L19349S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L19349S0O0
namespace FifthStrict.CloudRoute.Crop.P270L19349S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L19349S1O0
namespace FifthStrict.CloudRoute.Crop.P270L19791S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L19791S0O0
namespace FifthStrict.CloudRoute.Crop.P270L19791S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0063 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0063 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L19791S1O0
