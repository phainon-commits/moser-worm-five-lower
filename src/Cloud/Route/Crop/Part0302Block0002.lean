import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P302L462S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,5,1,6,4,0] [0],.land 302 462 3 0],[0,1,-9,126355152873327]⟩
def localLedger : Ledger := fun key => if key = (302,462,3,0) then some [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(126355152873327,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L462S3O0
namespace FifthStrict.CloudRoute.Crop.P302L463S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,1,6,4,0] [0],.land 302 463 3 0],[0,1,-9,288309639505153]⟩
def localLedger : Ledger := fun key => if key = (302,463,3,0) then some [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(288309639505153,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L463S3O0
namespace FifthStrict.CloudRoute.Crop.P302L484S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(8072702332061613,8610882487532388),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,6,4,0] [0],.land 302 484 0 0],[0,1,-9,56576740534819]⟩
def localLedger : Ledger := fun key => if key = (302,484,0,0) then some [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(8072702332061613,8610882487532388),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-1359848396685640,0),(56576740534819,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L484S0O0
namespace FifthStrict.CloudRoute.Crop.P302L484S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(8072702332061613,8610882487532388),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,6,4,0] [0],.land 302 484 1 0],[0,1,-9,94607297516157]⟩
def localLedger : Ledger := fun key => if key = (302,484,1,0) then some [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(8072702332061613,8610882487532388),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(94607297516157,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L484S1O0
namespace FifthStrict.CloudRoute.Crop.P302L548S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [4,32669672912987648,6,6,4,0,2,5,1,0,21450755583806464,5,0,2,1,6,4,0,4851942267979008,5,0,8,1,6,4,0,13085223273154816,6,4,0,2,8,1,6,0] [0],.corner [1,72057594037927936,5,0,9,1,6,4,0] [0],.land 302 548 3 0,.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [12,10,0,0,0]],[0,1,2,-9,2949211399309154,1,-7,11955419862132126,-7,9758164764829827,3,-5,10152692341978469]⟩
def localLedger : Ledger := fun key => if key = (302,548,3,0) then some [(0,4716158501352293),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-6799241983428197,-5439393586742557),(8610882487532388,10152692341978469),(0,1359848396685639),(9758164764829827,11955419862132126),(-5439393586742557,-2719696793371279),(2949211399309154,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L548S3O0
namespace FifthStrict.CloudRoute.Crop.P302L548S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,23092874031264000,6,0,9,1,11,6,4,0,48964720006663936,6,6,4,0,2,5,1,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P302L548S4O0
namespace FifthStrict.CloudRoute.Crop.P302L549S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,27551565951516928,6,6,4,0,2,5,1,0,21021104241336832,5,0,2,1,6,4,0,23484923845074176,6,4,0,2,8,1,6,0] [4,0,0],.corner [3,27551565951516928,6,6,4,0,2,5,1,0,21021104241336832,5,0,2,1,6,4,0,23484923845074176,6,4,0,2,8,1,6,0] [4,5,1,0,0,0,0],.land 302 549 4 0,.corner [1,72057594037927936,5,0,9,1,6,4,0] [0]],[0,1,2,-9,2835201153446404,3,-7,11773304381264428,-7,9383798181917057,1,-5,10351623903566798]⟩
def localLedger : Ledger := fun key => if key = (302,549,4,0) then some [(0,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-6799241983428197,-5439393586742557),(8610882487532388,10351623903566798),(0,1359848396685639),(9383798181917057,11773304381264428),(-5439393586742557,-2719696793371279),(2835201153446404,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L549S4O0
namespace FifthStrict.CloudRoute.Crop.P302L576S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 576 9 0],[0,1,-9,2290673444516829]⟩
def localLedger : Ledger := fun key => if key = (302,576,9,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2290673444516829,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L576S9O0
namespace FifthStrict.CloudRoute.Crop.P302L579S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(14148475504056880,21222713256085320),(-2719696793371279,0),(9687242798473936,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,6,4,7,1,2,0] [0],.land 302 579 6 0],[0,1,-9,2334962924116301]⟩
def localLedger : Ledger := fun key => if key = (302,579,6,0) then some [(0,4716158501352293),(116724922908469264,120262041784483484),(14148475504056880,21222713256085320),(-2719696793371279,0),(9687242798473936,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2334962924116301,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L579S6O0
namespace FifthStrict.CloudRoute.Crop.P302L602S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 602 2 0],[0,1,-9,2198312902782774]⟩
def localLedger : Ledger := fun key => if key = (302,602,2,0) then some [(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2198312902782774,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L602S2O0
namespace FifthStrict.CloudRoute.Crop.P302L602S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 602 3 0],[0,1,-9,2524616349896306]⟩
def localLedger : Ledger := fun key => if key = (302,602,3,0) then some [(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-1359848396685640,0),(2524616349896306,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L602S3O0
namespace FifthStrict.CloudRoute.Crop.P302L610S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 610 4 0],[0,1,-9,3061180253532810]⟩
def localLedger : Ledger := fun key => if key = (302,610,4,0) then some [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3061180253532810,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L610S4O0
namespace FifthStrict.CloudRoute.Crop.P302L635S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,3,1,11,6,4,0] [0],.land 302 635 2 0],[0,1,-9,2309050292724322]⟩
def localLedger : Ledger := fun key => if key = (302,635,2,0) then some [(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2309050292724322,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L635S2O0
namespace FifthStrict.CloudRoute.Crop.P302L635S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 635 3 0],[0,1,-9,3069396980980955]⟩
def localLedger : Ledger := fun key => if key = (302,635,3,0) then some [(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3069396980980955,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L635S3O0
namespace FifthStrict.CloudRoute.Crop.P302L635S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 635 4 0,.corner [1,72057594037927936,7,0,9,1,11,6,4,7,1,1,0] [0]],[0,1,-9,3813737515873943,2,-7,12900278666834158,0,-5,10289010898379422]⟩
def localLedger : Ledger := fun key => if key = (302,635,4,0) then some [(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(9687242798473936,10289010898379422),(1359848396685639,2039772595028458),(11839963420357033,12900278666834158),(-2719696793371279,-1359848396685640),(3813737515873943,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L635S4O0
namespace FifthStrict.CloudRoute.Crop.P302L635S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.corner [1,72057594037927936,7,0,9,8,1,11,6,4,1,4,0] [0]],[0,1,-9,3229080932824645,0,-3,12379916066049770]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P302L635S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0302Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P302L462S3O0.localLedger,P302L462S3O0.packet,P302L462S3O0.box),(P302L463S3O0.localLedger,P302L463S3O0.packet,P302L463S3O0.box),(P302L484S0O0.localLedger,P302L484S0O0.packet,P302L484S0O0.box),(P302L484S1O0.localLedger,P302L484S1O0.packet,P302L484S1O0.box),(P302L548S3O0.localLedger,P302L548S3O0.packet,P302L548S3O0.box),(P302L548S4O0.localLedger,P302L548S4O0.packet,P302L548S4O0.box),(P302L549S4O0.localLedger,P302L549S4O0.packet,P302L549S4O0.box),(P302L576S9O0.localLedger,P302L576S9O0.packet,P302L576S9O0.box),(P302L579S6O0.localLedger,P302L579S6O0.packet,P302L579S6O0.box),(P302L602S2O0.localLedger,P302L602S2O0.packet,P302L602S2O0.box),(P302L602S3O0.localLedger,P302L602S3O0.packet,P302L602S3O0.box),(P302L610S4O0.localLedger,P302L610S4O0.packet,P302L610S4O0.box),(P302L635S2O0.localLedger,P302L635S2O0.packet,P302L635S2O0.box),(P302L635S3O0.localLedger,P302L635S3O0.packet,P302L635S3O0.box),(P302L635S4O0.localLedger,P302L635S4O0.packet,P302L635S4O0.box),(P302L635S5O0.localLedger,P302L635S5O0.packet,P302L635S5O0.box)]
private theorem batchOK_Part0302Block0002 : CropRoute.batchPackets batchRows_Part0302Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P302L462S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L462S3O0
namespace FifthStrict.CloudRoute.Crop.P302L463S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L463S3O0
namespace FifthStrict.CloudRoute.Crop.P302L484S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L484S0O0
namespace FifthStrict.CloudRoute.Crop.P302L484S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L484S1O0
namespace FifthStrict.CloudRoute.Crop.P302L548S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L548S3O0
namespace FifthStrict.CloudRoute.Crop.P302L548S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L548S4O0
namespace FifthStrict.CloudRoute.Crop.P302L549S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L549S4O0
namespace FifthStrict.CloudRoute.Crop.P302L576S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L576S9O0
namespace FifthStrict.CloudRoute.Crop.P302L579S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L579S6O0
namespace FifthStrict.CloudRoute.Crop.P302L602S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L602S2O0
namespace FifthStrict.CloudRoute.Crop.P302L602S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L602S3O0
namespace FifthStrict.CloudRoute.Crop.P302L610S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L610S4O0
namespace FifthStrict.CloudRoute.Crop.P302L635S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L635S2O0
namespace FifthStrict.CloudRoute.Crop.P302L635S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L635S3O0
namespace FifthStrict.CloudRoute.Crop.P302L635S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L635S4O0
namespace FifthStrict.CloudRoute.Crop.P302L635S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L635S5O0
