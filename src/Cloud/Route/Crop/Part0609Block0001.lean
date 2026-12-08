import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P609L835S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,7,1,5,4,12,2,2,6,1,1,7,1,0,0] [0],.land 609 835 1 0],[0,1,0,-6,4664589262818154,-4,802035609287276]⟩
def localLedger : Ledger := fun key => if key = (609,835,1,0) then some [(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(802035609287276,5439393586742556),(-7534522176590841,-6996342021120067),(0,4664589262818154),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L835S1O0
namespace FifthStrict.CloudRoute.Crop.P609L835S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 835 2 0,.corner [1,72057594037927936,8,0,9,2,7,1,5,4,12,2,2,6,1,1,7,1,0,0] [0]],[0,1,-6,5101705039771033]⟩
def localLedger : Ledger := fun key => if key = (609,835,2,0) then some [(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-8072702332061615,-7534522176590841),(0,5101705039771033),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L835S2O0
namespace FifthStrict.CloudRoute.Crop.P609L847S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(332489174345336692,336026293221350912),(0,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,7,1,5,0,6,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,0,9,2,7,1,5,0] [0],.land 609 847 2 0],[0,1,2,-9,-8001614633239437,-5,-8087266612968561]⟩
def localLedger : Ledger := fun key => if key = (609,847,2,0) then some [(66026219018932111,70742377520284405),(332489174345336692,336026293221350912),(0,14148475504056880),(8159090380113834,10878787173485113),(-8087266612968561,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8001614633239437,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P609L847S2O0
namespace FifthStrict.CloudRoute.Crop.P609L926S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-6189071787913905),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,4,12,2,1,5,1,1,2,1,0,0] [0],.land 609 926 0 0],[0,1,-7,-8576159374117392]⟩
def localLedger : Ledger := fun key => if key = (609,926,0,0) then some [(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-6189071787913905),(0,2719696793371278),(-8576159374117392,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L926S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1096S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(331604894626333137,332489174345336692),(0,7074237752028440),(10198862975142293,10878787173485113),(-5650891632443131,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1096 0 0,.corner [1,72057594037927936,7,0,9,2,1,8,5,12,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,-4766239469575578]⟩
def localLedger : Ledger := fun key => if key = (609,1096,0,0) then some [(58951981266903670,61310060517579817),(331604894626333137,332489174345336692),(0,7074237752028440),(10198862975142293,10878787173485113),(-5650891632443131,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-4766239469575578),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1096S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1096S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(331604894626333137,332489174345336692),(0,7074237752028440),(10198862975142293,10878787173485113),(-5650891632443131,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 609 1096 1 0,.corner [1,72057594037927936,7,0,9,2,10,1,8,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,-4766239469575578]⟩
def localLedger : Ledger := fun key => if key = (609,1096,1,0) then some [(58951981266903670,61310060517579817),(331604894626333137,332489174345336692),(0,7074237752028440),(10198862975142293,10878787173485113),(-5650891632443131,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-4766239469575578),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1096S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1096S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(0,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1096 2 0,.corner [1,72057594037927936,6,0,9,2,1,5,12,2,1,4,1,1,2,1,0,0] [0]],[0,1,-7,-4370845039570659]⟩
def localLedger : Ledger := fun key => if key = (609,1096,2,0) then some [(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(0,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6458161865649292,-4370845039570659),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1096S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1134S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(0,3537118876014220),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1134 0 0,.corner [1,72057594037927936,6,0,2,7,1,5,12,0] [0]],[0,1,-6,5200523383082766]⟩
def localLedger : Ledger := fun key => if key = (609,1134,0,0) then some [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(0,3537118876014220),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,5200523383082766),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1134S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1140S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1140 0 0,.corner [1,72057594037927936,7,0,2,7,1,8,5,12,0] [0]],[0,1,-7,-5554053792103528,1,-6,5424824982379969]⟩
def localLedger : Ledger := fun key => if key = (609,1140,0,0) then some [(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5424824982379969),(-6458161865649292,-5554053792103528),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1140S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1183S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1183 1 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-4608264723862467]⟩
def localLedger : Ledger := fun key => if key = (609,1183,1,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4608264723862467),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1183S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1198S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1198 0 0,.corner [1,72057594037927936,6,0,2,1,11,5,12,1,1,0] [0]],[0,1,-7,-4609429174582120]⟩
def localLedger : Ledger := fun key => if key = (609,1198,0,0) then some [(61310060517579817,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-1359848396685640,0),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1198S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1198S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1198 1 0,.corner [1,72057594037927936,6,0,2,1,11,5,12,1,1,0] [0]],[0,1,-7,-4747601772877667]⟩
def localLedger : Ledger := fun key => if key = (609,1198,1,0) then some [(61310060517579817,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4747601772877667),(-1359848396685640,0),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1198S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1219S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1219 1 0,.corner [1,72057594037927936,7,0,2,7,1,8,5,12,1,4,0] [0]],[0,1,-7,-5342213833119245]⟩
def localLedger : Ledger := fun key => if key = (609,1219,1,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-5342213833119245),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1219S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1242S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-339962099171410,0),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 609 1242 0 0,.corner [1,72057594037927936,7,0,2,10,1,8,5,12,1,4,0] [0]],[0,1,-7,-4608263282710586]⟩
def localLedger : Ledger := fun key => if key = (609,1242,0,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4608263282710586),(-339962099171410,0),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1242S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1250S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-339962099171410,0),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 609 1250 0 0,.corner [4,45413877903178496,8,12,0,9,6,2,7,1,5,2,3,7,1,1,2,1,0,0,12891598932586496,6,1,4,12,0,9,2,2,1,5,1,1,12,1,0,0,7113756141648896,9,12,0,9,6,2,7,1,3,5,2,3,8,1,1,2,1,2,0,3,1,1,2,1,0,0,0,6638361060514048,7,5,12,0,9,6,2,1,2,0,4,1,1,12,1,0,0] [2,0,12,9,0,8,0,5,0,0,0]],[0,1,-7,-4673812634855008]⟩
def localLedger : Ledger := fun key => if key = (609,1250,0,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4673812634855008),(-339962099171410,0),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1250S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1367S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(336026293221350912,336468433080852689),(1768559438007110,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-169981049585705,0),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,8,5,12,1,4,0] [0],.land 609 1367 0 0],[0,1,-5,-5185629798971067]⟩
def localLedger : Ledger := fun key => if key = (609,1367,0,0) then some [(61310060517579817,63668139768255964),(336026293221350912,336468433080852689),(1768559438007110,3537118876014220),(4079545190056917,5439393586742556),(-5185629798971067,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-169981049585705,0),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1367S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0609Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P609L835S1O0.localLedger,P609L835S1O0.packet,P609L835S1O0.box),(P609L835S2O0.localLedger,P609L835S2O0.packet,P609L835S2O0.box),(P609L847S2O0.localLedger,P609L847S2O0.packet,P609L847S2O0.box),(P609L926S0O0.localLedger,P609L926S0O0.packet,P609L926S0O0.box),(P609L1096S0O0.localLedger,P609L1096S0O0.packet,P609L1096S0O0.box),(P609L1096S1O0.localLedger,P609L1096S1O0.packet,P609L1096S1O0.box),(P609L1096S2O0.localLedger,P609L1096S2O0.packet,P609L1096S2O0.box),(P609L1134S0O0.localLedger,P609L1134S0O0.packet,P609L1134S0O0.box),(P609L1140S0O0.localLedger,P609L1140S0O0.packet,P609L1140S0O0.box),(P609L1183S1O0.localLedger,P609L1183S1O0.packet,P609L1183S1O0.box),(P609L1198S0O0.localLedger,P609L1198S0O0.packet,P609L1198S0O0.box),(P609L1198S1O0.localLedger,P609L1198S1O0.packet,P609L1198S1O0.box),(P609L1219S1O0.localLedger,P609L1219S1O0.packet,P609L1219S1O0.box),(P609L1242S0O0.localLedger,P609L1242S0O0.packet,P609L1242S0O0.box),(P609L1250S0O0.localLedger,P609L1250S0O0.packet,P609L1250S0O0.box),(P609L1367S0O0.localLedger,P609L1367S0O0.packet,P609L1367S0O0.box)]
private theorem batchOK_Part0609Block0001 : CropRoute.batchPackets batchRows_Part0609Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P609L835S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L835S1O0
namespace FifthStrict.CloudRoute.Crop.P609L835S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L835S2O0
namespace FifthStrict.CloudRoute.Crop.P609L847S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L847S2O0
namespace FifthStrict.CloudRoute.Crop.P609L926S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L926S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1096S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1096S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1096S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1096S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1096S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1096S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1134S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1134S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1140S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1140S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1183S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1183S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1198S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1198S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1198S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1198S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1219S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1219S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1242S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1242S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1250S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1250S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1367S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1367S0O0
