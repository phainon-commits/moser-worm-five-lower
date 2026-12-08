import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P638L1186S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [4,28382526961330432,5,0,2,1,11,4,0,26513155234064896,5,0,2,1,3,4,0,6466897514299392,5,0,8,1,5,4,0,10695014328233216,5,0,9,1,5,4,0] [2,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P638L1186S5O0
namespace FifthStrict.CloudRoute.Crop.P638L1502S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(247598321320995409,254672559073023850),(17685594380071100,19454153818078210),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,7,8,1,11,5,4,0] [0],.corner [1,72057594037927936,8,0,9,8,1,11,5,4,6,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,9,7,1,11,5,4,0] [0]],[0,1,-7,10763603109415485,2,-2,251135440197009629]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P638L1502S0O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,8,3,11,4,12,1,3,0] [0],.land 638 1691 1 0,.corner [1,72057594037927936,7,0,7,8,3,11,4,12,2,0,3,1,1,7,1,0,0] [0]],[0,1,-7,4664706716696435,2,-5,8083222740791152]⟩
def localLedger : Ledger := fun key => if key = (638,1691,1,0) then some [(0,4716158501352293),(226375608064910089,240524083568966969),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(4305441243766194,8083222740791152),(10878787173485113,16318180760227669),(4664706716696435,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1691S1O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,7,8,3,1,11,4,12,2,0,4,1,1,7,1,0,0] [0],.land 638 1691 2 0],[0,1,-7,1274340712288576]⟩
def localLedger : Ledger := fun key => if key = (638,1691,2,0) then some [(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(1274340712288576,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1691S2O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,8,3,11,4,12,1,1,0] [0],.land 638 1691 3 0],[0,1,-7,3221067407791687]⟩
def localLedger : Ledger := fun key => if key = (638,1691,3,0) then some [(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(3221067407791687,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1691S3O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,3,1,11,5,6,12,1,1,0] [0],.land 638 1691 4 0],[0,1,-5,2181448543474138]⟩
def localLedger : Ledger := fun key => if key = (638,1691,4,0) then some [(0,4716158501352293),(226375608064910089,240524083568966969),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(2181448543474138,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1691S4O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(226375608064910089,240524083568966969),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,1,5,6,12,1,1,0] [0],.land 638 1691 5 0],[0,1,-5,880779427475983]⟩
def localLedger : Ledger := fun key => if key = (638,1691,5,0) then some [(0,4716158501352293),(226375608064910089,240524083568966969),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(880779427475983,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1691S5O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,3,1,11,5,6,12,1,1,0] [0],.land 638 1691 6 0],[0,1,-5,682532413031014]⟩
def localLedger : Ledger := fun key => if key = (638,1691,6,0) then some [(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(682532413031014,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1691S6O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,3,1,11,5,6,12,1,1,0] [0],.land 638 1691 8 0],[0,1,-5,4026969627575039]⟩
def localLedger : Ledger := fun key => if key = (638,1691,8,0) then some [(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(4026969627575039,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1691S8O0
namespace FifthStrict.CloudRoute.Crop.P638L1895S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(12969435878718806,14148475504056880),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(13768465016442095,13938446066027800),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,7,10,3,1,11,5,4,12,2,0,4,1,1,7,1,0,2,1,4,1,1,5,1,0,0] [0],.land 638 1895 0 0],[0,1,-7,6578969304357638]⟩
def localLedger : Ledger := fun key => if key = (638,1895,0,0) then some [(12969435878718806,14148475504056880),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(13768465016442095,13938446066027800),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6578969304357638,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1895S0O0
namespace FifthStrict.CloudRoute.Crop.P638L1895S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(12969435878718806,14148475504056880),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13768465016442095),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,7,10,3,1,11,5,4,12,2,0,4,1,1,7,1,0,2,1,4,1,1,5,1,0,0] [0],.land 638 1895 1 0],[0,1,-7,6633944925152935]⟩
def localLedger : Ledger := fun key => if key = (638,1895,1,0) then some [(12969435878718806,14148475504056880),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13768465016442095),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6633944925152935,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1895S1O0
namespace FifthStrict.CloudRoute.Crop.P638L1895S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(12969435878718806,14148475504056880),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(13598483966856391,13768465016442095),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,7,10,3,1,5,4,12,2,0,4,1,1,7,1,0,0] [0],.land 638 1895 2 0],[0,1,-7,6519116105021914]⟩
def localLedger : Ledger := fun key => if key = (638,1895,2,0) then some [(12969435878718806,14148475504056880),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(13598483966856391,13768465016442095),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6519116105021914,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1895S2O0
namespace FifthStrict.CloudRoute.Crop.P638L1946S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(15327515129394953,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6592706904516984),(6459279884256785,6629260933842490),(7399977137723145,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,1,11,5,4,2,0,3,1,1,9,1,0,0] [0],.land 638 1946 0 0],[0,1,-4,15292623214810681]⟩
def localLedger : Ledger := fun key => if key = (638,1946,0,0) then some [(15327515129394953,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(15292623214810681,16318180760227669),(6458161865649291,6592706904516984),(6459279884256785,6629260933842490),(7399977137723145,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1946S0O0
namespace FifthStrict.CloudRoute.Crop.P638L2567S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10198862975142293,10878787173485113),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(1883630544147709,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 638 2567 0 0,.corner [1,72057594037927936,7,0,7,10,1,3,4,12,2,0,3,1,1,7,1,0,0] [0]],[0,1,-5,10534777734364582]⟩
def localLedger : Ledger := fun key => if key = (638,2567,0,0) then some [(0,4716158501352293),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10198862975142293,10878787173485113),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(1883630544147709,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P638L2567S0O0
namespace FifthStrict.CloudRoute.Crop.P638L2873S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,10,1,11,5,4,2,1,4,1,1,1,1,0,0] [0],.corner [2,52441873112176384,7,6,0,7,10,1,11,5,2,0,3,1,1,0,1,0,0,19615720925751552,8,6,0,9,7,10,1,11,5,2,0,4,1,1,0,1,0,0] [9,0,0],.corner [1,72057594037927936,7,0,2,10,1,11,5,4,2,1,5,1,1,10,1,0,0] [0]],[0,1,-3,3537118876014220,2,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P638L2873S3O0
namespace FifthStrict.CloudRoute.Crop.P638L2873S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [2,52441873112176384,7,6,0,7,10,1,11,5,2,0,3,1,1,0,1,0,0,19615720925751552,8,6,0,9,7,10,1,11,5,2,0,4,1,1,0,1,0,0] [0],.land 638 2873 4 0],[0,1,-9,19889337106348]⟩
def localLedger : Ledger := fun key => if key = (638,2873,4,0) then some [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(19889337106348,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P638L2873S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0638Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P638L1186S5O0.localLedger,P638L1186S5O0.packet,P638L1186S5O0.box),(P638L1502S0O0.localLedger,P638L1502S0O0.packet,P638L1502S0O0.box),(P638L1691S1O0.localLedger,P638L1691S1O0.packet,P638L1691S1O0.box),(P638L1691S2O0.localLedger,P638L1691S2O0.packet,P638L1691S2O0.box),(P638L1691S3O0.localLedger,P638L1691S3O0.packet,P638L1691S3O0.box),(P638L1691S4O0.localLedger,P638L1691S4O0.packet,P638L1691S4O0.box),(P638L1691S5O0.localLedger,P638L1691S5O0.packet,P638L1691S5O0.box),(P638L1691S6O0.localLedger,P638L1691S6O0.packet,P638L1691S6O0.box),(P638L1691S8O0.localLedger,P638L1691S8O0.packet,P638L1691S8O0.box),(P638L1895S0O0.localLedger,P638L1895S0O0.packet,P638L1895S0O0.box),(P638L1895S1O0.localLedger,P638L1895S1O0.packet,P638L1895S1O0.box),(P638L1895S2O0.localLedger,P638L1895S2O0.packet,P638L1895S2O0.box),(P638L1946S0O0.localLedger,P638L1946S0O0.packet,P638L1946S0O0.box),(P638L2567S0O0.localLedger,P638L2567S0O0.packet,P638L2567S0O0.box),(P638L2873S3O0.localLedger,P638L2873S3O0.packet,P638L2873S3O0.box),(P638L2873S4O0.localLedger,P638L2873S4O0.packet,P638L2873S4O0.box)]
private theorem batchOK_Part0638Block0001 : CropRoute.batchPackets batchRows_Part0638Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P638L1186S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1186S5O0
namespace FifthStrict.CloudRoute.Crop.P638L1502S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1502S0O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1691S1O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1691S2O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1691S3O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1691S4O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1691S5O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1691S6O0
namespace FifthStrict.CloudRoute.Crop.P638L1691S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1691S8O0
namespace FifthStrict.CloudRoute.Crop.P638L1895S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1895S0O0
namespace FifthStrict.CloudRoute.Crop.P638L1895S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1895S1O0
namespace FifthStrict.CloudRoute.Crop.P638L1895S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1895S2O0
namespace FifthStrict.CloudRoute.Crop.P638L1946S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1946S0O0
namespace FifthStrict.CloudRoute.Crop.P638L2567S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L2567S0O0
namespace FifthStrict.CloudRoute.Crop.P638L2873S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L2873S3O0
namespace FifthStrict.CloudRoute.Crop.P638L2873S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L2873S4O0
