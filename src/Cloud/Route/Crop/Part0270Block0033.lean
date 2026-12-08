import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L8533S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 8533 4 0,.corner [2,48778117528674048,5,0,2,1,4,7,0,23279476509253888,5,0,8,1,4,7,0] [0]],[0,1,-5,9302074061638942]⟩
def localLedger : Ledger := fun key => if key = (270,8533,4,0) then some [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9302074061638942),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8533S4O0
namespace FifthStrict.CloudRoute.Crop.P270L8545S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-16998104958570491,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,4,7,1,2,0] [0],.land 270 8545 0 0],[0,1,-9,483744246054821]⟩
def localLedger : Ledger := fun key => if key = (270,8545,0,0) then some [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-16998104958570491,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(483744246054821,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8545S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8552S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,9956332876209323),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,4,7,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,0,9,10,1,4,7,1,3,0] [0],.land 270 8552 0 0],[0,1,2,-9,1479717825663598,-6,-14761372117582595,0,-4,-14118449043418288]⟩
def localLedger : Ledger := fun key => if key = (270,8552,0,0) then some [(0,4716158501352293),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-14958332363542032,-14118449043418288),(9687242798473936,9956332876209323),(-14761372117582595,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(1479717825663598,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8552S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8552S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,4,7,9,1,3,0] [0],.land 270 8552 1 0],[0,1,-9,2183922280677460]⟩
def localLedger : Ledger := fun key => if key = (270,8552,1,0) then some [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2183922280677460,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8552S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8552S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,8,10,1,4,7,9,2,0,4,1,1,2,1,0,0] [0],.land 270 8552 2 0],[0,1,-9,2648481192319683]⟩
def localLedger : Ledger := fun key => if key = (270,8552,2,0) then some [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2648481192319683,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8552S2O0
namespace FifthStrict.CloudRoute.Crop.P270L8552S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,4,7,0] [0],.land 270 8552 5 0],[0,1,-9,710330791658966]⟩
def localLedger : Ledger := fun key => if key = (270,8552,5,0) then some [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(710330791658966,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8552S5O0
namespace FifthStrict.CloudRoute.Crop.P270L8552S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,4,7,0] [0],.land 270 8552 7 0],[0,1,-9,332050760813996]⟩
def localLedger : Ledger := fun key => if key = (270,8552,7,0) then some [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(332050760813996,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8552S7O0
namespace FifthStrict.CloudRoute.Crop.P270L8554S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-13598483966856393,-12238635570170754),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,6,4,7,0] [0],.land 270 8554 0 0],[0,1,-9,2326606404935722]⟩
def localLedger : Ledger := fun key => if key = (270,8554,0,0) then some [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-13598483966856393,-12238635570170754),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(2326606404935722,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8554S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8554S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-13598483966856393,-12238635570170754),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,0,2,10,1,6,4,7,1,3,0] [0],.land 270 8554 1 0],[0,1,-9,2317793040608943]⟩
def localLedger : Ledger := fun key => if key = (270,8554,1,0) then some [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-13598483966856393,-12238635570170754),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(2317793040608943,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8554S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8554S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,6,4,7,0] [0],.land 270 8554 5 0],[0,1,-9,386470096983320]⟩
def localLedger : Ledger := fun key => if key = (270,8554,5,0) then some [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(386470096983320,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8554S5O0
namespace FifthStrict.CloudRoute.Crop.P270L8554S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 8554 17 0,.corner [1,72057594037927936,7,0,2,5,1,11,4,7,1,3,0] [0]],[0,1,-9,6074651174053109]⟩
def localLedger : Ledger := fun key => if key = (270,8554,17,0) then some [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,6074651174053109)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8554S17O0
namespace FifthStrict.CloudRoute.Crop.P270L8555S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,6,4,7,0] [0],.land 270 8555 0 0],[0,1,-9,2326677021377880]⟩
def localLedger : Ledger := fun key => if key = (270,8555,0,0) then some [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(2326677021377880,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8555S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8555S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,9,0,2,10,1,6,4,7,12,1,3,0] [0],.land 270 8555 1 0],[0,1,-9,2390160482301234]⟩
def localLedger : Ledger := fun key => if key = (270,8555,1,0) then some [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(2390160482301234,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8555S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8555S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,6,4,7,1,1,0] [0],.land 270 8555 5 0],[0,1,-9,313201214789615]⟩
def localLedger : Ledger := fun key => if key = (270,8555,5,0) then some [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(313201214789615,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8555S5O0
namespace FifthStrict.CloudRoute.Crop.P270L8555S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,6,4,7,1,1,0] [0],.land 270 8555 6 0],[0,1,-9,327232269500680]⟩
def localLedger : Ledger := fun key => if key = (270,8555,6,0) then some [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(327232269500680,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8555S6O0
namespace FifthStrict.CloudRoute.Crop.P270L8555S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 8555 15 0,.corner [1,72057594037927936,7,0,2,5,1,11,4,7,1,3,0] [0]],[0,1,-9,6050366323710446]⟩
def localLedger : Ledger := fun key => if key = (270,8555,15,0) then some [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(4305441243766194,6050366323710446)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8555S15O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0033 : List (Ledger × CropRoute.Packet × Box) := [(P270L8533S4O0.localLedger,P270L8533S4O0.packet,P270L8533S4O0.box),(P270L8545S0O0.localLedger,P270L8545S0O0.packet,P270L8545S0O0.box),(P270L8552S0O0.localLedger,P270L8552S0O0.packet,P270L8552S0O0.box),(P270L8552S1O0.localLedger,P270L8552S1O0.packet,P270L8552S1O0.box),(P270L8552S2O0.localLedger,P270L8552S2O0.packet,P270L8552S2O0.box),(P270L8552S5O0.localLedger,P270L8552S5O0.packet,P270L8552S5O0.box),(P270L8552S7O0.localLedger,P270L8552S7O0.packet,P270L8552S7O0.box),(P270L8554S0O0.localLedger,P270L8554S0O0.packet,P270L8554S0O0.box),(P270L8554S1O0.localLedger,P270L8554S1O0.packet,P270L8554S1O0.box),(P270L8554S5O0.localLedger,P270L8554S5O0.packet,P270L8554S5O0.box),(P270L8554S17O0.localLedger,P270L8554S17O0.packet,P270L8554S17O0.box),(P270L8555S0O0.localLedger,P270L8555S0O0.packet,P270L8555S0O0.box),(P270L8555S1O0.localLedger,P270L8555S1O0.packet,P270L8555S1O0.box),(P270L8555S5O0.localLedger,P270L8555S5O0.packet,P270L8555S5O0.box),(P270L8555S6O0.localLedger,P270L8555S6O0.packet,P270L8555S6O0.box),(P270L8555S15O0.localLedger,P270L8555S15O0.packet,P270L8555S15O0.box)]
private theorem batchOK_Part0270Block0033 : CropRoute.batchPackets batchRows_Part0270Block0033 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L8533S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8533S4O0
namespace FifthStrict.CloudRoute.Crop.P270L8545S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8545S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8552S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8552S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8552S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8552S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8552S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8552S2O0
namespace FifthStrict.CloudRoute.Crop.P270L8552S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8552S5O0
namespace FifthStrict.CloudRoute.Crop.P270L8552S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8552S7O0
namespace FifthStrict.CloudRoute.Crop.P270L8554S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8554S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8554S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8554S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8554S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8554S5O0
namespace FifthStrict.CloudRoute.Crop.P270L8554S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8554S17O0
namespace FifthStrict.CloudRoute.Crop.P270L8555S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8555S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8555S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8555S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8555S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8555S5O0
namespace FifthStrict.CloudRoute.Crop.P270L8555S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8555S6O0
namespace FifthStrict.CloudRoute.Crop.P270L8555S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0033 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0033 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8555S15O0
