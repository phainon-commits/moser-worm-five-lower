import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P380L1193S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,4759469388399736),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.land 380 1193 1 0,.corner [1,72057594037927936,8,0,9,8,5,10,1,11,4,1,5,0] [0]],[0,1,-5,6268088344096045]⟩
def localLedger : Ledger := fun key => if key = (380,1193,1,0) then some [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6268088344096045),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,4759469388399736),(-538180155470775,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L1193S1O0
namespace FifthStrict.CloudRoute.Crop.P380L1304S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(0,3537118876014220),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(-269090077735388,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,3,1,4,12,1,1,0] [0],.land 380 1304 1 0],[0,1,-7,4502215400989027]⟩
def localLedger : Ledger := fun key => if key = (380,1304,1,0) then some [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(0,3537118876014220),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4502215400989027,6458161865649291),(1359848396685639,2719696793371278),(-269090077735388,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L1304S1O0
namespace FifthStrict.CloudRoute.Crop.P380L1304S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,10,3,1,6,4,12,2,0,4,1,1,8,1,0,0] [0],.land 380 1304 2 0],[0,1,-7,7161949827769614]⟩
def localLedger : Ledger := fun key => if key = (380,1304,2,0) then some [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(7161949827769614,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L1304S2O0
namespace FifthStrict.CloudRoute.Crop.P380L1349S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(-134545038867694,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,3,1,4,1,3,0] [0],.land 380 1349 0 0],[0,1,-7,4607869848247139]⟩
def localLedger : Ledger := fun key => if key = (380,1349,0,0) then some [(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(4607869848247139,6458161865649291),(1359848396685639,2719696793371278),(-134545038867694,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L1349S0O0
namespace FifthStrict.CloudRoute.Crop.P380L1349S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(-269090077735388,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,3,1,4,0] [0],.land 380 1349 1 0],[0,1,-7,5047150955900857]⟩
def localLedger : Ledger := fun key => if key = (380,1349,1,0) then some [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(5047150955900857,6458161865649291),(1359848396685639,2719696793371278),(-269090077735388,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L1349S1O0
namespace FifthStrict.CloudRoute.Crop.P380L1383S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(4305441243766194,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(-269090077735388,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,3,1,4,2,0,3,1,1,9,1,0,0] [0],.land 380 1383 0 0,.corner [1,72057594037927936,6,0,9,8,5,3,4,1,5,0] [0]],[0,1,-7,4374000441613580,2,-5,6168886654384030]⟩
def localLedger : Ledger := fun key => if key = (380,1383,0,0) then some [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(4305441243766194,6168886654384030),(10878787173485113,13598483966856391),(4374000441613580,6458161865649291),(1359848396685639,2719696793371278),(-269090077735388,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L1383S0O0
namespace FifthStrict.CloudRoute.Crop.P380L1661S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,10,3,1,6,4,2,2,6,1,1,10,1,0,0] [0],.land 380 1661 6 0],[0,1,-7,4359589643381935]⟩
def localLedger : Ledger := fun key => if key = (380,1661,6,0) then some [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4359589643381935,8610882487532388),(0,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L1661S6O0
namespace FifthStrict.CloudRoute.Crop.P380L1666S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,3,1,4,2,1,5,1,1,8,1,0,0] [0],.land 380 1666 0 0],[0,1,-7,5595129503008909]⟩
def localLedger : Ledger := fun key => if key = (380,1666,0,0) then some [(4716158501352293,7074237752028440),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5595129503008909,8610882487532388),(0,5439393586742556),(-538180155470775,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L1666S0O0
namespace FifthStrict.CloudRoute.Crop.P380L1666S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,3,1,4,2,1,5,1,1,8,1,0,0] [0],.land 380 1666 1 0],[0,1,-7,5758759328702116]⟩
def localLedger : Ledger := fun key => if key = (380,1666,1,0) then some [(4716158501352293,7074237752028440),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(5758759328702116,8610882487532388),(0,5439393586742556),(-538180155470775,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L1666S1O0
namespace FifthStrict.CloudRoute.Crop.P380L2040S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-269090077735388,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,10,1,4,12,1,1,0] [0],.land 380 2040 0 0],[0,1,-7,4710404201683408]⟩
def localLedger : Ledger := fun key => if key = (380,2040,0,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(4710404201683408,8610882487532388),(0,1359848396685639),(-269090077735388,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L2040S0O0
namespace FifthStrict.CloudRoute.Crop.P380L2040S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,5,10,1,4,12,2,2,6,1,1,5,1,0,0] [0],.land 380 2040 2 0],[0,1,-7,4789237371288723]⟩
def localLedger : Ledger := fun key => if key = (380,2040,2,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4789237371288723,8610882487532388),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L2040S2O0
namespace FifthStrict.CloudRoute.Crop.P380L2040S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,8,5,10,3,1,4,12,2,2,6,1,1,5,1,0,2,1,4,1,1,12,1,0,0] [0],.land 380 2040 3 0],[0,1,-7,4492891868896459]⟩
def localLedger : Ledger := fun key => if key = (380,2040,3,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4492891868896459,8610882487532388),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L2040S3O0
namespace FifthStrict.CloudRoute.Crop.P380L2080S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(7534522176590839,8072702332061613),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(-269090077735388,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,10,1,4,1,6,0] [0],.land 380 2080 0 0],[0,1,-7,5432010565657430]⟩
def localLedger : Ledger := fun key => if key = (380,2080,0,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(7534522176590839,8072702332061613),(0,2719696793371278),(5432010565657430,8610882487532388),(0,1359848396685639),(-269090077735388,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L2080S0O0
namespace FifthStrict.CloudRoute.Crop.P380L2080S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,10,1,4,1,6,0] [0],.land 380 2080 1 0],[0,1,-7,5324952436467459]⟩
def localLedger : Ledger := fun key => if key = (380,2080,1,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(5324952436467459,8610882487532388),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L2080S1O0
namespace FifthStrict.CloudRoute.Crop.P380L2080S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,10,1,4,1,6,0] [0],.land 380 2080 2 0],[0,1,-7,5465791165742411]⟩
def localLedger : Ledger := fun key => if key = (380,2080,2,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(0,5439393586742556),(5465791165742411,8610882487532388),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L2080S2O0
namespace FifthStrict.CloudRoute.Crop.P380L2080S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,10,1,4,1,6,0] [0],.land 380 2080 3 0],[0,1,-7,5465791165742411]⟩
def localLedger : Ledger := fun key => if key = (380,2080,3,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(5465791165742411,8610882487532388),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L2080S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0380Block0004 : List (Ledger × CropRoute.Packet × Box) := [(P380L1193S1O0.localLedger,P380L1193S1O0.packet,P380L1193S1O0.box),(P380L1304S1O0.localLedger,P380L1304S1O0.packet,P380L1304S1O0.box),(P380L1304S2O0.localLedger,P380L1304S2O0.packet,P380L1304S2O0.box),(P380L1349S0O0.localLedger,P380L1349S0O0.packet,P380L1349S0O0.box),(P380L1349S1O0.localLedger,P380L1349S1O0.packet,P380L1349S1O0.box),(P380L1383S0O0.localLedger,P380L1383S0O0.packet,P380L1383S0O0.box),(P380L1661S6O0.localLedger,P380L1661S6O0.packet,P380L1661S6O0.box),(P380L1666S0O0.localLedger,P380L1666S0O0.packet,P380L1666S0O0.box),(P380L1666S1O0.localLedger,P380L1666S1O0.packet,P380L1666S1O0.box),(P380L2040S0O0.localLedger,P380L2040S0O0.packet,P380L2040S0O0.box),(P380L2040S2O0.localLedger,P380L2040S2O0.packet,P380L2040S2O0.box),(P380L2040S3O0.localLedger,P380L2040S3O0.packet,P380L2040S3O0.box),(P380L2080S0O0.localLedger,P380L2080S0O0.packet,P380L2080S0O0.box),(P380L2080S1O0.localLedger,P380L2080S1O0.packet,P380L2080S1O0.box),(P380L2080S2O0.localLedger,P380L2080S2O0.packet,P380L2080S2O0.box),(P380L2080S3O0.localLedger,P380L2080S3O0.packet,P380L2080S3O0.box)]
private theorem batchOK_Part0380Block0004 : CropRoute.batchPackets batchRows_Part0380Block0004 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P380L1193S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L1193S1O0
namespace FifthStrict.CloudRoute.Crop.P380L1304S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L1304S1O0
namespace FifthStrict.CloudRoute.Crop.P380L1304S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L1304S2O0
namespace FifthStrict.CloudRoute.Crop.P380L1349S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L1349S0O0
namespace FifthStrict.CloudRoute.Crop.P380L1349S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L1349S1O0
namespace FifthStrict.CloudRoute.Crop.P380L1383S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L1383S0O0
namespace FifthStrict.CloudRoute.Crop.P380L1661S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L1661S6O0
namespace FifthStrict.CloudRoute.Crop.P380L1666S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L1666S0O0
namespace FifthStrict.CloudRoute.Crop.P380L1666S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L1666S1O0
namespace FifthStrict.CloudRoute.Crop.P380L2040S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L2040S0O0
namespace FifthStrict.CloudRoute.Crop.P380L2040S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L2040S2O0
namespace FifthStrict.CloudRoute.Crop.P380L2040S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L2040S3O0
namespace FifthStrict.CloudRoute.Crop.P380L2080S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L2080S0O0
namespace FifthStrict.CloudRoute.Crop.P380L2080S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L2080S1O0
namespace FifthStrict.CloudRoute.Crop.P380L2080S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L2080S2O0
namespace FifthStrict.CloudRoute.Crop.P380L2080S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0004 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0004 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L2080S3O0
