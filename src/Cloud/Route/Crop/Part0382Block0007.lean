import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P382L3831S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8072702332061613),(12238635570170752,13598483966856391),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 3831 1 0,.corner [1,72057594037927936,9,0,8,5,3,1,11,6,4,12,1,8,0] [0]],[0,1,-9,4254255852417293]⟩
def localLedger : Ledger := fun key => if key = (382,3831,1,0) then some [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8072702332061613),(12238635570170752,13598483966856391),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4254255852417293)] else (none)
end FifthStrict.CloudRoute.Crop.P382L3831S1O0
namespace FifthStrict.CloudRoute.Crop.P382L3831S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(13598483966856391,14958332363542030),(7534522176590839,8072702332061613),(10878787173485113,12238635570170752),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,10,1,11,6,4,2,1,5,1,1,10,1,0,0] [0],.land 382 3831 2 0],[0,1,-9,598629991685132]⟩
def localLedger : Ledger := fun key => if key = (382,3831,2,0) then some [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(13598483966856391,14958332363542030),(7534522176590839,8072702332061613),(10878787173485113,12238635570170752),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(598629991685132,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L3831S2O0
namespace FifthStrict.CloudRoute.Crop.P382L3831S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(7534522176590839,8072702332061613),(12238635570170752,13598483966856391),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,10,1,11,6,4,0] [0],.land 382 3831 4 0],[0,1,-9,90529558269550]⟩
def localLedger : Ledger := fun key => if key = (382,3831,4,0) then some [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(7534522176590839,8072702332061613),(12238635570170752,13598483966856391),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(90529558269550,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L3831S4O0
namespace FifthStrict.CloudRoute.Crop.P382L3836S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,6,4,7,1,4,0] [0],.land 382 3836 7 0],[0,1,-9,12726812258978]⟩
def localLedger : Ledger := fun key => if key = (382,3836,7,0) then some [(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(12726812258978,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L3836S7O0
namespace FifthStrict.CloudRoute.Crop.P382L3836S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,10,1,11,6,4,2,1,4,1,1,1,1,0,0] [0],.land 382 3836 17 0,.corner [1,72057594037927936,5,0,10,1,6,4,0] [0]],[0,1,-9,746511630201350,2,-6,16246271604833461]⟩
def localLedger : Ledger := fun key => if key = (382,3836,17,0) then some [(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,16246271604833461),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(746511630201350,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L3836S17O0
namespace FifthStrict.CloudRoute.Crop.P382L3836S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,3,1,6,4,0] [0],.land 382 3836 28 0],[0,1,-9,147032800058451]⟩
def localLedger : Ledger := fun key => if key = (382,3836,28,0) then some [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(147032800058451,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L3836S28O0
namespace FifthStrict.CloudRoute.Crop.P382L3836S34O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,11,6,4,0] [0],.land 382 3836 34 0],[0,1,-9,99012178239695]⟩
def localLedger : Ledger := fun key => if key = (382,3836,34,0) then some [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(99012178239695,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L3836S34O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,10,1,4,0] [0],.land 382 4358 1 0,.corner [1,72057594037927936,6,0,10,1,6,4,7,1,1,0] [0]],[0,1,-9,60276897988667,2,-7,12651109991834466]⟩
def localLedger : Ledger := fun key => if key = (382,4358,1,0) then some [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12651109991834466),(0,2719696793371278),(60276897988667,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L4358S1O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,10,1,4,0] [0],.land 382 4358 2 0,.corner [1,72057594037927936,6,0,10,1,6,4,7,0] [0]],[0,1,-9,60276897988667,2,-7,12253477452958730]⟩
def localLedger : Ledger := fun key => if key = (382,4358,2,0) then some [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12253477452958730),(0,2719696793371278),(60276897988667,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L4358S2O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,10,1,4,0] [0],.land 382 4358 3 0,.corner [1,72057594037927936,6,0,10,1,6,4,7,0] [0]],[0,1,-9,60276897988667,2,-7,12093581651788568]⟩
def localLedger : Ledger := fun key => if key = (382,4358,3,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12093581651788568),(0,2719696793371278),(60276897988667,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L4358S3O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,10,1,4,0] [0],.land 382 4358 4 0,.corner [1,72057594037927936,6,0,10,1,6,4,7,1,1,0] [0]],[0,1,-9,60276897988667,2,-7,12738931625720072]⟩
def localLedger : Ledger := fun key => if key = (382,4358,4,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12738931625720072),(0,2719696793371278),(60276897988667,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L4358S4O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,10,1,4,7,0] [6,0,0],.corner [1,72057594037927936,6,0,8,10,1,4,7,2,1,4,1,1,10,1,0,0] [0]],[0,1,-2,123799160660497704]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P382L4358S5O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,10,1,4,0] [0],.land 382 4358 6 0,.corner [1,72057594037927936,6,0,10,1,6,4,7,0] [0]],[0,1,-9,60276897988667,2,-7,12582124933606316]⟩
def localLedger : Ledger := fun key => if key = (382,4358,6,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12582124933606316),(0,2719696793371278),(60276897988667,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L4358S6O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,10,1,4,0] [0],.land 382 4358 7 0,.corner [1,72057594037927936,6,0,10,1,6,4,7,1,1,0] [0]],[0,1,-9,143434243812197,2,-7,12500789924336004,0,-5,12327386206587492]⟩
def localLedger : Ledger := fun key => if key = (382,4358,7,0) then some [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12327386206587492),(5439393586742556,8159090380113834),(8610882487532388,12500789924336004),(0,2719696793371278),(143434243812197,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L4358S7O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,10,1,4,0] [0],.land 382 4358 8 0,.corner [1,72057594037927936,6,0,10,1,6,4,7,1,1,0] [0]],[0,1,-9,167758005255640,2,-7,12653151383473561,0,-5,12431187332526949]⟩
def localLedger : Ledger := fun key => if key = (382,4358,8,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12431187332526949),(5439393586742556,8159090380113834),(8610882487532388,12653151383473561),(0,2719696793371278),(167758005255640,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L4358S8O0
namespace FifthStrict.CloudRoute.Crop.P382L4412S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,1,6,4,12,1,3,0] [0],.land 382 4412 1 0],[0,1,-7,8898072352026192]⟩
def localLedger : Ledger := fun key => if key = (382,4412,1,0) then some [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(8898072352026192,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L4412S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0382Block0007 : List (Ledger × CropRoute.Packet × Box) := [(P382L3831S1O0.localLedger,P382L3831S1O0.packet,P382L3831S1O0.box),(P382L3831S2O0.localLedger,P382L3831S2O0.packet,P382L3831S2O0.box),(P382L3831S4O0.localLedger,P382L3831S4O0.packet,P382L3831S4O0.box),(P382L3836S7O0.localLedger,P382L3836S7O0.packet,P382L3836S7O0.box),(P382L3836S17O0.localLedger,P382L3836S17O0.packet,P382L3836S17O0.box),(P382L3836S28O0.localLedger,P382L3836S28O0.packet,P382L3836S28O0.box),(P382L3836S34O0.localLedger,P382L3836S34O0.packet,P382L3836S34O0.box),(P382L4358S1O0.localLedger,P382L4358S1O0.packet,P382L4358S1O0.box),(P382L4358S2O0.localLedger,P382L4358S2O0.packet,P382L4358S2O0.box),(P382L4358S3O0.localLedger,P382L4358S3O0.packet,P382L4358S3O0.box),(P382L4358S4O0.localLedger,P382L4358S4O0.packet,P382L4358S4O0.box),(P382L4358S5O0.localLedger,P382L4358S5O0.packet,P382L4358S5O0.box),(P382L4358S6O0.localLedger,P382L4358S6O0.packet,P382L4358S6O0.box),(P382L4358S7O0.localLedger,P382L4358S7O0.packet,P382L4358S7O0.box),(P382L4358S8O0.localLedger,P382L4358S8O0.packet,P382L4358S8O0.box),(P382L4412S1O0.localLedger,P382L4412S1O0.packet,P382L4412S1O0.box)]
private theorem batchOK_Part0382Block0007 : CropRoute.batchPackets batchRows_Part0382Block0007 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P382L3831S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L3831S1O0
namespace FifthStrict.CloudRoute.Crop.P382L3831S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L3831S2O0
namespace FifthStrict.CloudRoute.Crop.P382L3831S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L3831S4O0
namespace FifthStrict.CloudRoute.Crop.P382L3836S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L3836S7O0
namespace FifthStrict.CloudRoute.Crop.P382L3836S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L3836S17O0
namespace FifthStrict.CloudRoute.Crop.P382L3836S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L3836S28O0
namespace FifthStrict.CloudRoute.Crop.P382L3836S34O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L3836S34O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L4358S1O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L4358S2O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L4358S3O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L4358S4O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L4358S5O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L4358S6O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L4358S7O0
namespace FifthStrict.CloudRoute.Crop.P382L4358S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L4358S8O0
namespace FifthStrict.CloudRoute.Crop.P382L4412S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0007 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0007 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L4412S1O0
