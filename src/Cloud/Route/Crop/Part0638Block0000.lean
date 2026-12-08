import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P638L25S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(252903999635016739,254672559073023850),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,5,6,0] [0],.land 638 25 0 0],[0,1,-5,6565532724797386]⟩
def localLedger : Ledger := fun key => if key = (638,25,0,0) then some [(0,9432317002704587),(252903999635016739,254672559073023850),(0,7074237752028440),(10878787173485113,13598483966856391),(6565532724797386,8610882487532388),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P638L25S0O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,1,11,5,6,0] [0],.land 638 1041 3 0,.corner [1,72057594037927936,6,0,2,1,11,5,6,0] [0]],[0,1,2,-7,14547638485026995,-5,2495491390962116]⟩
def localLedger : Ledger := fun key => if key = (638,1041,3,0) then some [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(2495491390962116,8610882487532388),(0,5439393586742556),(8610882487532388,14547638485026995),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1041S3O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,1,11,5,4,0] [0],.corner [1,72057594037927936,5,0,2,1,5,6,0] [0],.corner [1,72057594037927936,7,0,2,8,1,11,5,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,12916323731298582,2,1,-7,12916323731298582,-2,233449845816938529]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P638L1041S4O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,1,11,5,6,0] [0],.land 638 1041 5 0,.corner [1,72057594037927936,6,0,2,1,11,5,6,0] [0]],[0,1,2,-7,14680968813003194,-5,836646312855573]⟩
def localLedger : Ledger := fun key => if key = (638,1041,5,0) then some [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(836646312855573,8610882487532388),(0,5439393586742556),(8610882487532388,14680968813003194),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1041S5O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,3,1,5,6,0] [0],.land 638 1041 6 0,.corner [1,72057594037927936,5,0,2,1,5,6,0] [0]],[0,1,2,-7,14976009352367431,-5,762535797963505]⟩
def localLedger : Ledger := fun key => if key = (638,1041,6,0) then some [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(762535797963505,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,14976009352367431),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1041S6O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,1,11,5,6,0] [0],.land 638 1041 7 0,.corner [1,72057594037927936,6,0,2,1,11,5,6,0] [0]],[0,1,2,-7,15499508493628917,-5,952067446409586]⟩
def localLedger : Ledger := fun key => if key = (638,1041,7,0) then some [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,5439393586742556),(952067446409586,8610882487532388),(0,5439393586742556),(8610882487532388,15499508493628917),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1041S7O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 638 1041 8 0,.corner [1,72057594037927936,6,0,2,1,11,5,6,0] [0]],[0,1,-7,15573195309868043]⟩
def localLedger : Ledger := fun key => if key = (638,1041,8,0) then some [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,15573195309868043),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1041S8O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 638 1041 9 0,.corner [1,72057594037927936,5,0,2,1,5,6,0] [0]],[0,1,-7,16613405046456703]⟩
def localLedger : Ledger := fun key => if key = (638,1041,9,0) then some [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,16613405046456703),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1041S9O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 638 1041 10 0,.corner [1,72057594037927936,8,0,9,8,10,1,11,5,4,2,2,6,1,1,10,1,0,0] [0]],[0,1,-5,16605318743253767]⟩
def localLedger : Ledger := fun key => if key = (638,1041,10,0) then some [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,16605318743253767),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1041S10O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,38031302583534336,5,0,8,1,5,4,0,34026291454393600,5,0,9,1,5,4,0] [2,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P638L1041S11O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,1,11,5,4,2,2,6,1,1,10,1,0,0] [0],.corner [1,72057594037927936,4,0,1,5,4,0] [0]],[0,1,-5,12916323731298582,0,1,-5,12916323731298582,-2,247598321320995409]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P638L1041S13O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 638 1041 15 0,.corner [1,72057594037927936,5,0,9,10,1,4,0] [0]],[0,1,-5,16011628299639935]⟩
def localLedger : Ledger := fun key => if key = (638,1041,15,0) then some [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,16011628299639935),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1041S15O0
namespace FifthStrict.CloudRoute.Crop.P638L1186S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(0,1359848396685639),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 638 1186 0 0,.corner [1,72057594037927936,5,0,9,1,3,4,0] [0]],[0,1,-5,14853412723599121]⟩
def localLedger : Ledger := fun key => if key = (638,1186,0,0) then some [(14148475504056880,16506554754733027),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14853412723599121),(0,5439393586742556),(8610882487532388,17221764975064777),(0,1359848396685639),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1186S0O0
namespace FifthStrict.CloudRoute.Crop.P638L1186S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,2,8,3,1,5,4,6,12,2,1,5,1,1,8,1,0,2,3,5,1,1,0,1,0,0] [0],.corner [1,72057594037927936,6,0,2,3,1,5,6,2,1,4,1,1,3,1,0,0] [0]],[0,1,-7,12916323731298582,0,1,-7,12916323731298582,-2,233449845816938529]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P638L1186S2O0
namespace FifthStrict.CloudRoute.Crop.P638L1186S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 638 1186 3 0,.corner [1,72057594037927936,6,0,2,3,1,5,6,2,1,4,1,1,3,1,0,0] [0]],[0,1,-7,16909969603934842]⟩
def localLedger : Ledger := fun key => if key = (638,1186,3,0) then some [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,16909969603934842),(0,2719696793371278),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1186S3O0
namespace FifthStrict.CloudRoute.Crop.P638L1186S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 638 1186 4 0,.corner [1,72057594037927936,7,0,9,8,1,3,5,4,2,1,5,1,1,8,1,0,0] [0]],[0,1,-5,13851314248497121]⟩
def localLedger : Ledger := fun key => if key = (638,1186,4,0) then some [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,13851314248497121),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P638L1186S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0638Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P638L25S0O0.localLedger,P638L25S0O0.packet,P638L25S0O0.box),(P638L1041S3O0.localLedger,P638L1041S3O0.packet,P638L1041S3O0.box),(P638L1041S4O0.localLedger,P638L1041S4O0.packet,P638L1041S4O0.box),(P638L1041S5O0.localLedger,P638L1041S5O0.packet,P638L1041S5O0.box),(P638L1041S6O0.localLedger,P638L1041S6O0.packet,P638L1041S6O0.box),(P638L1041S7O0.localLedger,P638L1041S7O0.packet,P638L1041S7O0.box),(P638L1041S8O0.localLedger,P638L1041S8O0.packet,P638L1041S8O0.box),(P638L1041S9O0.localLedger,P638L1041S9O0.packet,P638L1041S9O0.box),(P638L1041S10O0.localLedger,P638L1041S10O0.packet,P638L1041S10O0.box),(P638L1041S11O0.localLedger,P638L1041S11O0.packet,P638L1041S11O0.box),(P638L1041S13O0.localLedger,P638L1041S13O0.packet,P638L1041S13O0.box),(P638L1041S15O0.localLedger,P638L1041S15O0.packet,P638L1041S15O0.box),(P638L1186S0O0.localLedger,P638L1186S0O0.packet,P638L1186S0O0.box),(P638L1186S2O0.localLedger,P638L1186S2O0.packet,P638L1186S2O0.box),(P638L1186S3O0.localLedger,P638L1186S3O0.packet,P638L1186S3O0.box),(P638L1186S4O0.localLedger,P638L1186S4O0.packet,P638L1186S4O0.box)]
private theorem batchOK_Part0638Block0000 : CropRoute.batchPackets batchRows_Part0638Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P638L25S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L25S0O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1041S3O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1041S4O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1041S5O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1041S6O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1041S7O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1041S8O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1041S9O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1041S10O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1041S11O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1041S13O0
namespace FifthStrict.CloudRoute.Crop.P638L1041S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1041S15O0
namespace FifthStrict.CloudRoute.Crop.P638L1186S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1186S0O0
namespace FifthStrict.CloudRoute.Crop.P638L1186S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1186S2O0
namespace FifthStrict.CloudRoute.Crop.P638L1186S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1186S3O0
namespace FifthStrict.CloudRoute.Crop.P638L1186S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0638Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0638Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P638L1186S4O0
