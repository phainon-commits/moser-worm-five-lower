import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P382L7165S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,1614540466412322)]
def packet : CropRoute.Packet := ⟨#[.land 382 7165 0 0,.corner [1,72057594037927936,6,0,9,8,1,11,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-5,5215314645410932]⟩
def localLedger : Ledger := fun key => if key = (382,7165,0,0) then some [(0,9432317002704587),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(4305441243766194,5215314645410932),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,1614540466412322)] else (none)
end FifthStrict.CloudRoute.Crop.P382L7165S0O0
namespace FifthStrict.CloudRoute.Crop.P382L7554S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10021836815373623),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,1,11,4,1,3,0] [0],.land 382 7554 0 0],[0,1,-7,4398265836405852]⟩
def localLedger : Ledger := fun key => if key = (382,7554,0,0) then some [(9432317002704587,10021836815373623),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(4398265836405852,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L7554S0O0
namespace FifthStrict.CloudRoute.Crop.P382L7584S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,5,10,1,11,4,2,0,4,1,1,9,1,0,0] [0],.land 382 7584 1 0],[0,1,-7,4389433737104624]⟩
def localLedger : Ledger := fun key => if key = (382,7584,1,0) then some [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(4389433737104624,6458161865649291),(0,1359848396685639),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P382L7584S1O0
namespace FifthStrict.CloudRoute.Crop.P382L7584S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,5,10,1,11,4,2,0,4,1,1,9,1,0,0] [0],.land 382 7584 2 0],[0,1,-7,4430975660643429]⟩
def localLedger : Ledger := fun key => if key = (382,7584,2,0) then some [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(4430975660643429,6458161865649291),(0,1359848396685639),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P382L7584S2O0
namespace FifthStrict.CloudRoute.Crop.P382L7733S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,11,4,0] [0],.land 382 7733 2 0,.corner [1,72057594037927936,5,0,8,1,11,4,0] [0]],[0,1,-7,5015706463014586,2,-5,8105687416308416]⟩
def localLedger : Ledger := fun key => if key = (382,7733,2,0) then some [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,8105687416308416),(0,2719696793371278),(5015706463014586,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L7733S2O0
namespace FifthStrict.CloudRoute.Crop.P382L7951S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10198862975142293,10878787173485113),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(1359848396685639,2039772595028458),(2152720621883097,2690900777353871)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,11,4,0] [0],.land 382 7951 0 0,.corner [1,72057594037927936,6,0,8,10,1,11,4,0] [0]],[0,1,-7,6581389718941372,2,-5,8262313964437078]⟩
def localLedger : Ledger := fun key => if key = (382,7951,0,0) then some [(11790396253380733,12969435878718806),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10198862975142293,10878787173485113),(7534522176590839,8262313964437078),(4079545190056917,5439393586742556),(6581389718941372,8610882487532388),(1359848396685639,2039772595028458),(2152720621883097,2690900777353871)] else (none)
end FifthStrict.CloudRoute.Crop.P382L7951S0O0
namespace FifthStrict.CloudRoute.Crop.P382L7951S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(10198862975142293,10878787173485113),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,1,11,4,0] [0],.land 382 7951 1 0],[0,1,-7,7291449574046757,0,-5,7812513889205703]⟩
def localLedger : Ledger := fun key => if key = (382,7951,1,0) then some [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(10198862975142293,10878787173485113),(7534522176590839,7812513889205703),(2719696793371278,5439393586742556),(7291449574046757,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P382L7951S1O0
namespace FifthStrict.CloudRoute.Crop.P382L8000S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10611356628042660),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 8000 0 0,.corner [1,72057594037927936,7,0,8,5,1,11,4,7,1,4,0] [0]],[0,1,-5,11788298846007781]⟩
def localLedger : Ledger := fun key => if key = (382,8000,0,0) then some [(9432317002704587,10611356628042660),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11788298846007781),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L8000S0O0
namespace FifthStrict.CloudRoute.Crop.P382L8010S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(12916323731298582,13185413809033969),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,679924198342819),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 8010 0 0,.corner [1,72057594037927936,5,0,1,11,6,4,0] [0],.corner [1,72057594037927936,5,0,5,1,6,4,0] [0]],[0,1,-7,12630634105912649,2,-6,4677492616182526]⟩
def localLedger : Ledger := fun key => if key = (382,8010,0,0) then some [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(12916323731298582,13185413809033969),(2719696793371278,4677492616182526),(10763603109415485,12630634105912649),(0,679924198342819),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L8010S0O0
namespace FifthStrict.CloudRoute.Crop.P382L8015S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 8015 3 0,.corner [1,72057594037927936,5,0,1,11,6,4,0] [0]],[0,1,-7,12849942834518963]⟩
def localLedger : Ledger := fun key => if key = (382,8015,3,0) then some [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(8159090380113834,10878787173485113),(8610882487532388,12849942834518963),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L8015S3O0
namespace FifthStrict.CloudRoute.Crop.P382L8058S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(12378143575827807,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,6,4,7,2,0,4,1,1,9,1,0,0] [0],.land 382 8058 0 0],[0,1,-9,65450633240590]⟩
def localLedger : Ledger := fun key => if key = (382,8058,0,0) then some [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(12378143575827807,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(65450633240590,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L8058S0O0
namespace FifthStrict.CloudRoute.Crop.P382L8064S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,679924198342819),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 8064 0 0,.corner [2,60510795183115264,6,4,0,2,10,1,11,2,0,3,1,1,0,1,0,0,11546798854812672,6,4,0,9,2,1,11,2,0,3,1,1,0,1,0,0] [0]],[0,1,-5,14597114670245317]⟩
def localLedger : Ledger := fun key => if key = (382,8064,0,0) then some [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,14597114670245317),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,679924198342819),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L8064S0O0
namespace FifthStrict.CloudRoute.Crop.P382L8064S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(8610882487532388,12916323731298582),(0,679924198342819),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 8064 1 0,.corner [2,60510795183115264,6,4,0,2,10,1,11,2,0,3,1,1,0,1,0,0,11546798854812672,6,4,0,9,2,1,11,2,0,3,1,1,0,1,0,0] [0]],[0,1,-5,14597114670245317]⟩
def localLedger : Ledger := fun key => if key = (382,8064,1,0) then some [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,14597114670245317),(0,2719696793371278),(8610882487532388,12916323731298582),(0,679924198342819),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L8064S1O0
namespace FifthStrict.CloudRoute.Crop.P382L8064S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 8064 3 0,.corner [1,72057594037927936,7,0,9,5,1,11,6,4,2,1,5,1,1,5,1,0,0] [0]],[0,1,-6,10429944743678503]⟩
def localLedger : Ledger := fun key => if key = (382,8064,3,0) then some [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10429944743678503),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L8064S3O0
namespace FifthStrict.CloudRoute.Crop.P382L8064S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,60510795183115264,6,4,0,2,10,1,11,2,0,3,1,1,0,1,0,0,11546798854812672,6,4,0,9,2,1,11,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0]],[0,1,-3,10611356628042660,0,1,-3,10611356628042660,-2,130873398412526144]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P382L8064S6O0
namespace FifthStrict.CloudRoute.Crop.P382L8064S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,60510795183115264,6,4,0,2,10,1,11,2,0,3,1,1,0,1,0,0,11546798854812672,6,4,0,9,2,1,11,2,0,3,1,1,0,1,0,0] [0],.land 382 8064 7 0,.corner [1,72057594037927936,8,0,9,10,1,11,6,4,7,2,1,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,2,-7,14796077216599082,3,-6,7090059407349855,0,-5,13932475598965801,-4,8970690554145735]⟩
def localLedger : Ledger := fun key => if key = (382,8064,7,0) then some [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(8970690554145735,10878787173485113),(12916323731298582,13932475598965801),(5439393586742556,7090059407349855),(12916323731298582,14796077216599082),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L8064S7O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0382Block0013 : List (Ledger × CropRoute.Packet × Box) := [(P382L7165S0O0.localLedger,P382L7165S0O0.packet,P382L7165S0O0.box),(P382L7554S0O0.localLedger,P382L7554S0O0.packet,P382L7554S0O0.box),(P382L7584S1O0.localLedger,P382L7584S1O0.packet,P382L7584S1O0.box),(P382L7584S2O0.localLedger,P382L7584S2O0.packet,P382L7584S2O0.box),(P382L7733S2O0.localLedger,P382L7733S2O0.packet,P382L7733S2O0.box),(P382L7951S0O0.localLedger,P382L7951S0O0.packet,P382L7951S0O0.box),(P382L7951S1O0.localLedger,P382L7951S1O0.packet,P382L7951S1O0.box),(P382L8000S0O0.localLedger,P382L8000S0O0.packet,P382L8000S0O0.box),(P382L8010S0O0.localLedger,P382L8010S0O0.packet,P382L8010S0O0.box),(P382L8015S3O0.localLedger,P382L8015S3O0.packet,P382L8015S3O0.box),(P382L8058S0O0.localLedger,P382L8058S0O0.packet,P382L8058S0O0.box),(P382L8064S0O0.localLedger,P382L8064S0O0.packet,P382L8064S0O0.box),(P382L8064S1O0.localLedger,P382L8064S1O0.packet,P382L8064S1O0.box),(P382L8064S3O0.localLedger,P382L8064S3O0.packet,P382L8064S3O0.box),(P382L8064S6O0.localLedger,P382L8064S6O0.packet,P382L8064S6O0.box),(P382L8064S7O0.localLedger,P382L8064S7O0.packet,P382L8064S7O0.box)]
private theorem batchOK_Part0382Block0013 : CropRoute.batchPackets batchRows_Part0382Block0013 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P382L7165S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L7165S0O0
namespace FifthStrict.CloudRoute.Crop.P382L7554S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L7554S0O0
namespace FifthStrict.CloudRoute.Crop.P382L7584S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L7584S1O0
namespace FifthStrict.CloudRoute.Crop.P382L7584S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L7584S2O0
namespace FifthStrict.CloudRoute.Crop.P382L7733S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L7733S2O0
namespace FifthStrict.CloudRoute.Crop.P382L7951S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L7951S0O0
namespace FifthStrict.CloudRoute.Crop.P382L7951S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L7951S1O0
namespace FifthStrict.CloudRoute.Crop.P382L8000S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L8000S0O0
namespace FifthStrict.CloudRoute.Crop.P382L8010S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L8010S0O0
namespace FifthStrict.CloudRoute.Crop.P382L8015S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L8015S3O0
namespace FifthStrict.CloudRoute.Crop.P382L8058S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L8058S0O0
namespace FifthStrict.CloudRoute.Crop.P382L8064S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L8064S0O0
namespace FifthStrict.CloudRoute.Crop.P382L8064S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L8064S1O0
namespace FifthStrict.CloudRoute.Crop.P382L8064S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L8064S3O0
namespace FifthStrict.CloudRoute.Crop.P382L8064S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L8064S6O0
namespace FifthStrict.CloudRoute.Crop.P382L8064S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0013 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0013 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L8064S7O0
