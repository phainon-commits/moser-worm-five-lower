import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P380L355S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,10,1,4,1,5,0] [0],.land 380 355 0 0],[0,1,-7,4380968410957048]⟩
def localLedger : Ledger := fun key => if key = (380,355,0,0) then some [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(4380968410957048,8610882487532388),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L355S0O0
namespace FifthStrict.CloudRoute.Crop.P380L355S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,10,11,4,0] [0],.land 380 355 1 0],[0,1,-7,2699240002711880]⟩
def localLedger : Ledger := fun key => if key = (380,355,1,0) then some [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(2699240002711880,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L355S1O0
namespace FifthStrict.CloudRoute.Crop.P380L355S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,6,4,2,1,5,1,1,8,1,0,0] [0],.land 380 355 2 0],[0,1,-7,2165242069999067]⟩
def localLedger : Ledger := fun key => if key = (380,355,2,0) then some [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(2165242069999067,8610882487532388),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L355S2O0
namespace FifthStrict.CloudRoute.Crop.P380L355S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,3,1,11,4,2,0,3,1,1,9,1,0,0] [0],.land 380 355 3 0],[0,1,-7,2570543698608260]⟩
def localLedger : Ledger := fun key => if key = (380,355,3,0) then some [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L355S3O0
namespace FifthStrict.CloudRoute.Crop.P380L355S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,10,1,4,1,5,0] [0],.land 380 355 4 0],[0,1,-7,4192578154800528]⟩
def localLedger : Ledger := fun key => if key = (380,355,4,0) then some [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(4192578154800528,8610882487532388),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L355S4O0
namespace FifthStrict.CloudRoute.Crop.P380L355S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,10,11,4,0] [0],.land 380 355 5 0],[0,1,-7,4600588428369606]⟩
def localLedger : Ledger := fun key => if key = (380,355,5,0) then some [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(4600588428369606,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L355S5O0
namespace FifthStrict.CloudRoute.Crop.P380L355S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,10,1,4,1,5,0] [0],.land 380 355 6 0],[0,1,-7,3988346036594769]⟩
def localLedger : Ledger := fun key => if key = (380,355,6,0) then some [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(3988346036594769,8610882487532388),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L355S6O0
namespace FifthStrict.CloudRoute.Crop.P380L355S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,3,1,4,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,4,0] [0],.land 380 355 7 0,.corner [1,72057594037927936,7,0,9,2,10,1,6,7,1,5,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,2,2,6,1,1,10,1,0,0] [0]],[0,1,2,-9,-3290182890265048,3,-7,11448697169914549,4,-6,9151875771474404,-5,3136850815335799]⟩
def localLedger : Ledger := fun key => if key = (380,355,7,0) then some [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3136850815335799,4305441243766194),(5439393586742556,9151875771474404),(8610882487532388,11448697169914549),(0,5439393586742556),(-3290182890265048,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L355S7O0
namespace FifthStrict.CloudRoute.Crop.P380L355S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 380 355 8 0,.corner [1,72057594037927936,7,0,9,2,10,1,6,7,2,1,5,1,1,2,1,0,0] [0]],[0,1,-7,14613865178555374]⟩
def localLedger : Ledger := fun key => if key = (380,355,8,0) then some [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(8610882487532388,14613865178555374),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L355S8O0
namespace FifthStrict.CloudRoute.Crop.P380L355S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 380 355 9 0,.corner [1,72057594037927936,8,0,9,2,10,1,5,6,7,2,1,5,1,1,2,1,0,0] [0]],[0,1,-7,13103975397116215]⟩
def localLedger : Ledger := fun key => if key = (380,355,9,0) then some [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,13103975397116215),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L355S9O0
namespace FifthStrict.CloudRoute.Crop.P380L415S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,589519812669036),(116724922908469264,120262041784483484),(2652839157010665,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(-269090077735388,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,10,1,4,0] [0],.land 380 415 0 0],[0,1,-7,4949293140317649]⟩
def localLedger : Ledger := fun key => if key = (380,415,0,0) then some [(0,589519812669036),(116724922908469264,120262041784483484),(2652839157010665,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(1359848396685639,2719696793371278),(4949293140317649,6458161865649291),(0,2719696793371278),(-269090077735388,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L415S0O0
namespace FifthStrict.CloudRoute.Crop.P380L429S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(884279719003555,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,1359848396685639),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,10,1,4,12,1,1,0] [0],.land 380 429 0 0],[0,1,-7,4439301915634512]⟩
def localLedger : Ledger := fun key => if key = (380,429,0,0) then some [(0,1179039625338073),(120262041784483484,123799160660497704),(884279719003555,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(4439301915634512,6458161865649291),(0,1359848396685639),(-538180155470775,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L429S0O0
namespace FifthStrict.CloudRoute.Crop.P380L429S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,10,1,6,4,0] [0],.land 380 429 1 0],[0,1,-7,4871224501785077]⟩
def localLedger : Ledger := fun key => if key = (380,429,1,0) then some [(0,2358079250676146),(123799160660497704,127336279536511924),(0,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4871224501785077,6458161865649291),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L429S1O0
namespace FifthStrict.CloudRoute.Crop.P380L539S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(2652839157010665,3537118876014220),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,10,1,6,4,0] [0],.corner [1,72057594037927936,7,0,2,8,10,1,6,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,8,10,1,6,4,0] [0]],[0,1,-7,5381801554707742,2,-2,125567720098504814]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P380L539S0O0
namespace FifthStrict.CloudRoute.Crop.P380L539S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(2652839157010665,3537118876014220),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,5,10,1,11,6,4,0] [0],.land 380 539 1 0],[0,1,-7,4746450292524941]⟩
def localLedger : Ledger := fun key => if key = (380,539,1,0) then some [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(2652839157010665,3537118876014220),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,6799241983428195),(4746450292524941,6458161865649291),(2719696793371278,4079545190056917),(-538180155470775,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L539S1O0
namespace FifthStrict.CloudRoute.Crop.P380L1193S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,4759469388399736),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.land 380 1193 0 0,.corner [1,72057594037927936,8,0,9,8,5,10,1,11,4,1,5,0] [0]],[0,1,-5,6143721980818164]⟩
def localLedger : Ledger := fun key => if key = (380,1193,0,0) then some [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6143721980818164),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,4759469388399736),(-538180155470775,0)] else (none)
end FifthStrict.CloudRoute.Crop.P380L1193S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0380Block0003 : List (Ledger × CropRoute.Packet × Box) := [(P380L355S0O0.localLedger,P380L355S0O0.packet,P380L355S0O0.box),(P380L355S1O0.localLedger,P380L355S1O0.packet,P380L355S1O0.box),(P380L355S2O0.localLedger,P380L355S2O0.packet,P380L355S2O0.box),(P380L355S3O0.localLedger,P380L355S3O0.packet,P380L355S3O0.box),(P380L355S4O0.localLedger,P380L355S4O0.packet,P380L355S4O0.box),(P380L355S5O0.localLedger,P380L355S5O0.packet,P380L355S5O0.box),(P380L355S6O0.localLedger,P380L355S6O0.packet,P380L355S6O0.box),(P380L355S7O0.localLedger,P380L355S7O0.packet,P380L355S7O0.box),(P380L355S8O0.localLedger,P380L355S8O0.packet,P380L355S8O0.box),(P380L355S9O0.localLedger,P380L355S9O0.packet,P380L355S9O0.box),(P380L415S0O0.localLedger,P380L415S0O0.packet,P380L415S0O0.box),(P380L429S0O0.localLedger,P380L429S0O0.packet,P380L429S0O0.box),(P380L429S1O0.localLedger,P380L429S1O0.packet,P380L429S1O0.box),(P380L539S0O0.localLedger,P380L539S0O0.packet,P380L539S0O0.box),(P380L539S1O0.localLedger,P380L539S1O0.packet,P380L539S1O0.box),(P380L1193S0O0.localLedger,P380L1193S0O0.packet,P380L1193S0O0.box)]
private theorem batchOK_Part0380Block0003 : CropRoute.batchPackets batchRows_Part0380Block0003 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P380L355S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L355S0O0
namespace FifthStrict.CloudRoute.Crop.P380L355S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L355S1O0
namespace FifthStrict.CloudRoute.Crop.P380L355S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L355S2O0
namespace FifthStrict.CloudRoute.Crop.P380L355S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L355S3O0
namespace FifthStrict.CloudRoute.Crop.P380L355S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L355S4O0
namespace FifthStrict.CloudRoute.Crop.P380L355S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L355S5O0
namespace FifthStrict.CloudRoute.Crop.P380L355S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L355S6O0
namespace FifthStrict.CloudRoute.Crop.P380L355S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L355S7O0
namespace FifthStrict.CloudRoute.Crop.P380L355S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L355S8O0
namespace FifthStrict.CloudRoute.Crop.P380L355S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L355S9O0
namespace FifthStrict.CloudRoute.Crop.P380L415S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L415S0O0
namespace FifthStrict.CloudRoute.Crop.P380L429S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L429S0O0
namespace FifthStrict.CloudRoute.Crop.P380L429S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L429S1O0
namespace FifthStrict.CloudRoute.Crop.P380L539S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L539S0O0
namespace FifthStrict.CloudRoute.Crop.P380L539S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L539S1O0
namespace FifthStrict.CloudRoute.Crop.P380L1193S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0380Block0003 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0380Block0003 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P380L1193S0O0
